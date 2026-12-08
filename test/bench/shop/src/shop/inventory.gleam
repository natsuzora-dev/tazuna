//// Inventory: stock on hand per SKU. A placed order reserves all of its
//// lines or none; a cancelled order gives its reservation back; the
//// warehouse picks reserved orders. Staff hear when a SKU runs low.

import gleam/option.{type Option, None, Some}
import shop/mailer
import shop/orders/state as orders_state
import shop/shared.{
  type Caller, type Line, type OrderCancelled, type OrderPlaced, Staff,
  Warehouse,
}
import tazuna.{
  type ApplyContext, type CommandContext, type Id, type QueryContext,
  type ReactionContext, type Source,
}
import tazuna/bag.{type Bag}
import tazuna/duration
import tazuna/table.{type Table}

/// Units on hand per SKU, and the lines each order holds.
pub type Records {
  Records(stock: Table(String, Int), reservations: Table(Id, Bag(Line)))
}

pub fn reservation_events() -> Source(Records, shared.Reservation) {
  tazuna.source(name: "reservation")
}

pub type Event {
  OrderArrived(placed: OrderPlaced)
  OrderWithdrawn(cancelled: OrderCancelled)
  Restocked(sku: String, quantity: Int)
  StockReserved(order: Id, lines: Bag(Line))
  StockRefused(order: Id, missing: Bag(String))
  DuplicateArrival(order: Id)
  StockReleased(order: Id, lines: Bag(Line))
  Picked(order: Id)
}

pub type Rejection {
  OutOfStock(missing: Bag(String))
  AlreadyReserved
  NotReserved
}

pub type Restock {
  Restock(sku: String, quantity: Int)
}

pub type ReserveRequest {
  ReserveRequest(order: Id, lines: Bag(Line))
}

pub type Level {
  Plenty
  Low
}

const low_mark: Int = 5

pub fn service() -> tazuna.Service(Records) {
  tazuna.service(
    name: "inventory",
    initial: Records(stock: table.new(), reservations: table.new()),
    apply: apply,
    declarations: [
      tazuna.declare_command(restock()),
      tazuna.declare_command(reserve()),
      tazuna.declare_command(release()),
      tazuna.declare_command(pick()),
      tazuna.declare_query(stock_level()),
      tazuna.declare_source(reservation_events()),
    ],
    subscriptions: [
      tazuna.subscribe(
        to: orders_state.order_placed_events(),
        wrap: OrderArrived,
      ),
      tazuna.subscribe(
        to: orders_state.order_cancelled_events(),
        wrap: OrderWithdrawn,
      ),
    ],
    machines: [tazuna.any_machine(low_stock())],
    reactions: [allocate()],
    invariants: invariants(),
    responses: [an_arriving_order_is_answered_at_once()],
    cascade: 2,
    scenarios: [restocking_adds_up()],
  )
}

fn apply(ctx: ApplyContext(Records), event: Event) -> Records {
  let records = ctx.records
  case event {
    Restocked(sku, units) ->
      Records(
        ..records,
        stock: table.insert(records.stock, sku, on_hand(records, sku) + units),
      )
    StockReserved(order, lines) ->
      Records(
        stock: take(records.stock, lines),
        reservations: table.insert(records.reservations, order, lines),
      )
    StockReleased(order, lines) ->
      Records(
        stock: give_back(records.stock, lines),
        reservations: table.delete(records.reservations, order),
      )
    Picked(order) ->
      Records(
        ..records,
        reservations: table.delete(records.reservations, order),
      )
    OrderArrived(..)
    | OrderWithdrawn(..)
    | StockRefused(..)
    | DuplicateArrival(..) -> records
  }
}

fn on_hand(records: Records, sku: String) -> Int {
  case table.get(records.stock, sku) {
    Ok(units) -> units
    Error(Nil) -> 0
  }
}

fn take(stock: Table(String, Int), lines: Bag(Line)) -> Table(String, Int) {
  table.map_values(stock, with: fn(sku, units) { units - wanted(lines, sku) })
}

/// Units of the SKU across the lines, which may name it more than once.
fn wanted(lines: Bag(Line), sku: String) -> Int {
  bag.sum(
    bag.filter(lines, keeping: fn(line) { line.sku == sku }),
    of: quantity,
  )
}

fn quantity(line: Line) -> Int {
  line.quantity
}

fn give_back(
  stock: Table(String, Int),
  lines: Bag(Line),
) -> Table(String, Int) {
  table.map_values(stock, with: fn(sku, units) { units + wanted(lines, sku) })
}

pub fn restock() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Restock,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "restock",
    callers: tazuna.outside(Staff, [Warehouse]),
    accepts: [
      tazuna.rule("sku is given", fn(input: Restock) { input.sku != "" }),
      tazuna.rule("1 to 1000 units", fn(input: Restock) {
        input.quantity >= 1 && input.quantity <= 1000
      }),
    ],
    decide: fn(ctx) { Ok([Restocked(ctx.input.sku, ctx.input.quantity)]) },
    ensures: [
      tazuna.rule(
        "the units are on hand",
        fn(after: tazuna.After(Records, Caller, Restock)) {
          on_hand(after.records, after.ctx.input.sku)
          == on_hand(after.ctx.records, after.ctx.input.sku)
          + after.ctx.input.quantity
        },
      ),
    ],
  )
}

/// Reserves every line of the order, or rejects with the SKUs short of stock.
pub fn reserve() -> tazuna.Command(
  Records,
  Event,
  Caller,
  ReserveRequest,
  Rejection,
  tazuna.Sendable,
) {
  tazuna.command(
    name: "reserve",
    callers: tazuna.own(),
    accepts: [
      tazuna.rule("at least one line", fn(input: ReserveRequest) {
        bag.size(input.lines) >= 1
      }),
    ],
    decide: fn(ctx: CommandContext(Records, Caller, ReserveRequest)) {
      use <- tazuna.require(
        table.get(ctx.records.reservations, ctx.input.order) == Error(Nil),
        or: AlreadyReserved,
      )
      let short = missing(ctx.records, ctx.input.lines)
      use <- tazuna.require(bag.size(short) == 0, or: OutOfStock(short))
      Ok([StockReserved(ctx.input.order, ctx.input.lines)])
    },
    ensures: [
      tazuna.rule(
        "the order holds its lines",
        fn(after: tazuna.After(Records, Caller, ReserveRequest)) {
          table.get(after.records.reservations, after.ctx.input.order)
          == Ok(after.ctx.input.lines)
        },
      ),
    ],
  )
}

fn missing(records: Records, lines: Bag(Line)) -> Bag(String) {
  bag.map(
    bag.filter(lines, keeping: fn(line) {
      on_hand(records, line.sku) < wanted(lines, line.sku)
    }),
    with: fn(line) { line.sku },
  )
}

pub fn release() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Id,
  Rejection,
  tazuna.Sendable,
) {
  tazuna.command(
    name: "release",
    callers: tazuna.own(),
    accepts: [],
    decide: fn(ctx: CommandContext(Records, Caller, Id)) {
      use lines <- table.lookup(
        ctx.records.reservations,
        ctx.input,
        or: NotReserved,
      )
      Ok([StockReleased(ctx.input, lines)])
    },
    ensures: [
      tazuna.rule(
        "the reservation is gone",
        fn(after: tazuna.After(Records, Caller, Id)) {
          table.get(after.records.reservations, after.ctx.input) == Error(Nil)
        },
      ),
    ],
  )
}

/// The warehouse takes a reserved order off the shelves to pack it.
pub fn pick() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Id,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "pick",
    callers: tazuna.outside(Warehouse, []),
    accepts: [],
    decide: fn(ctx: CommandContext(Records, Caller, Id)) {
      use _lines <- table.lookup(
        ctx.records.reservations,
        ctx.input,
        or: NotReserved,
      )
      Ok([Picked(ctx.input)])
    },
    ensures: [
      tazuna.rule(
        "the order no longer holds stock",
        fn(after: tazuna.After(Records, Caller, Id)) {
          table.get(after.records.reservations, after.ctx.input) == Error(Nil)
        },
      ),
    ],
  )
}

pub fn stock_level() -> tazuna.Query(
  Records,
  Caller,
  String,
  Option(Int),
  tazuna.OutsideOnly,
) {
  tazuna.query(
    name: "stock level",
    callers: tazuna.outside(Staff, [Warehouse]),
    accepts: [],
    resolve: fn(ctx: QueryContext(Records, Caller, String)) {
      case table.get(ctx.records.stock, ctx.input) {
        Ok(units) -> Some(units)
        Error(Nil) -> None
      }
    },
  )
}

/// One instance per SKU stocked: staff are mailed when it drops under the
/// low mark.
fn low_stock() -> tazuna.Machine(Records, Event, String, Level) {
  tazuna.machine(
    name: "low stock",
    instances: fn(records: Records) { table.keys(records.stock) },
    initial: Plenty,
    on: fn(ctx, _event) {
      let low = on_hand(ctx.records, ctx.key) < low_mark
      case ctx.state, low {
        Plenty, True -> tazuna.Enter(Low)
        Low, False -> tazuna.Enter(Plenty)
        _, _ -> tazuna.Stay
      }
    },
    timers: tazuna.no_timers(),
    effect: fn(ctx) {
      case ctx.state {
        Plenty -> []
        Low -> [
          tazuna.request_command(
            command: mailer.send(),
            input: mailer.Mail(
              to: "stock@shop.example",
              subject: "Low stock: " <> ctx.key,
              body: "Reorder " <> ctx.key <> " soon.",
            ),
            on_answer: fn(_answer) { [] },
          ),
        ]
      }
    },
    invariants: [
      tazuna.rule(
        "low means under the mark",
        fn(ctx: tazuna.MachineContext(Records, String, Level)) {
          case ctx.state {
            Low -> on_hand(ctx.records, ctx.key) < low_mark
            Plenty -> True
          }
        },
      ),
    ],
  )
}

/// Reserves each arriving order and releases each withdrawn one.
fn allocate() -> tazuna.Reaction(Records, Event) {
  tazuna.reaction(
    name: "allocate",
    react: fn(ctx: ReactionContext(Records), event) {
      case event {
        OrderArrived(placed) -> [
          tazuna.send_command(
            command: reserve(),
            input: ReserveRequest(order: placed.order, lines: placed.lines),
            on_answer: fn(answer) {
              case answer {
                Ok(Nil) -> []
                Error(OutOfStock(short)) -> [StockRefused(placed.order, short)]
                Error(AlreadyReserved) -> [DuplicateArrival(placed.order)]
                Error(NotReserved) -> []
              }
            },
          ),
        ]
        OrderWithdrawn(cancelled) ->
          case table.get(ctx.records.reservations, cancelled.order) {
            Ok(_lines) -> [
              tazuna.send_command(
                command: release(),
                input: cancelled.order,
                on_answer: fn(_answer) { [] },
              ),
            ]
            Error(Nil) -> []
          }
        _ -> []
      }
    },
  )
}

fn invariants() -> List(tazuna.Rule(Records)) {
  [
    tazuna.rule("stock is never negative", fn(records: Records) {
      table.all(records.stock, satisfying: fn(_sku, units) { units >= 0 })
    }),
    tazuna.rule("every reservation holds a line", fn(records: Records) {
      table.all(records.reservations, satisfying: fn(_order, lines) {
        bag.size(lines) >= 1
      })
    }),
  ]
}

fn an_arriving_order_is_answered_at_once() -> tazuna.Response(Records, Event) {
  tazuna.response(
    name: "an arriving order is answered at once",
    after: fn(event) {
      case event {
        OrderArrived(..) -> True
        _ -> False
      }
    },
    then: fn(trigger, event) {
      case trigger, event {
        OrderArrived(placed), StockReserved(order: reserved, ..) ->
          reserved == placed.order
        OrderArrived(placed), StockRefused(order: refused, ..) ->
          refused == placed.order
        OrderArrived(placed), DuplicateArrival(order: again) ->
          again == placed.order
        _, _ -> False
      }
    },
    within: duration.milliseconds(0),
    deadline: fn(_records, _trigger) { None },
  )
}

fn restocking_adds_up() -> tazuna.Scenario(Records, Event, Caller) {
  tazuna.scenario(name: "restocking adds up", steps: [
    tazuna.step_command(
      command: restock(),
      caller: Staff,
      input: Restock(sku: "MUG-01", quantity: 3),
    ),
    tazuna.step_command(
      command: restock(),
      caller: Warehouse,
      input: Restock(sku: "MUG-01", quantity: 4),
    ),
    tazuna.step_query(query: stock_level(), caller: Warehouse, input: "MUG-01"),
  ])
}

/// How far prove, explore and search look in this service.
pub fn scope() -> tazuna.Scope {
  tazuna.scope(
    service: service(),
    bounds: tazuna.bounds(at_most: 2, except: [
      tazuna.bound(
        of: tazuna.table_field(fn(records: Records) { records.stock }),
        at_most: 3,
      ),
      tazuna.bound(
        of: tazuna.table_field(fn(records: Records) { records.reservations }),
        at_most: 3,
      ),
    ]),
    explore: tazuna.explore(
      depth: 6,
      states: 3000,
      items_at_most: 2,
      waits: [],
      values: [
        // A restock's units take the values around the rule's limits, and 4 and 5,
        // as stock is low below 5; stock is never negative, so an order's lines,
        // and a reservation's, try -1, 0 and 1 units.
        tazuna.values(of: tazuna.command_input(restock()), try: [
          tazuna.ints([4, 5]),
          tazuna.strings(["", "MUG-01"]),
        ]),
        tazuna.values(of: tazuna.command_input(reserve()), try: [
          tazuna.ints([-1, 0, 1]),
          tazuna.strings(["MUG-01"]),
        ]),
        tazuna.values(of: tazuna.query_input(stock_level()), try: [
          tazuna.strings(["MUG-01"]),
        ]),
        tazuna.values(
          of: tazuna.source_input(orders_state.order_placed_events()),
          try: [
            tazuna.ints([-1, 0, 1]),
            tazuna.strings(["MUG-01"]),
            tazuna.outside_ids(1),
          ],
        ),
        tazuna.values(
          of: tazuna.source_input(orders_state.order_cancelled_events()),
          try: [
            tazuna.strings(["cancelled by customer"]),
            tazuna.outside_ids(1),
          ],
        ),
        tazuna.values(of: tazuna.command_input(pick()), try: [
          tazuna.outside_ids(1),
        ]),
      ],
    ),
    search: tazuna.search(steps: 4),
  )
}

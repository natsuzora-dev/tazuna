//// Inventory: stock on hand per SKU. A placed order reserves all of its
//// lines or none; a cancelled order gives its reservation back; the
//// warehouse picks reserved orders. Staff hear when a SKU runs low.

import gleam/option
import shop/inventory
import shop/mailer
import shop/orders
import shop/shared
import tazuna
import tazuna/bag
import tazuna/duration
import tazuna/table

pub type Event {
  OrderArrived(placed: orders.OrderPlaced)
  OrderWithdrawn(cancelled: orders.OrderCancelled)
  Restocked(sku: String, quantity: Int)
  StockReserved(order: tazuna.Id, lines: bag.Bag(shared.Line))
  StockRefused(order: tazuna.Id, missing: bag.Bag(String))
  DuplicateArrival(order: tazuna.Id)
  StockReleased(order: tazuna.Id, lines: bag.Bag(shared.Line))
  Picked(order: tazuna.Id)
}

pub type Rejection {
  OutOfStock(missing: bag.Bag(String))
  AlreadyReserved
  NotReserved
}

pub type Restock {
  Restock(sku: String, quantity: Int)
}

pub type ReserveRequest {
  ReserveRequest(order: tazuna.Id, lines: bag.Bag(shared.Line))
}

pub type Level {
  Plenty
  Low
}

const low_mark: Int = 5

pub fn service() -> tazuna.Service(inventory.Data) {
  tazuna.service(
    name: "inventory",
    initial: inventory.Data(stock: table.new(), reservations: table.new()),
    apply: apply,
    declarations: [
      tazuna.declare_command(restock()),
      tazuna.declare_command(reserve()),
      tazuna.declare_command(release()),
      tazuna.declare_command(pick()),
      tazuna.declare_query(stock_level()),
      tazuna.declare_topic(inventory.reservation_events()),
    ],
    subscriptions: [
      tazuna.subscribe(to: orders.order_placed_events(), wrap: OrderArrived),
      tazuna.subscribe(
        to: orders.order_cancelled_events(),
        wrap: OrderWithdrawn,
      ),
    ],
    machines: [tazuna.any_machine(low_stock())],
    reactions: [allocate()],
    invariants: invariants(),
    deadlines: [an_arriving_order_is_answered_at_once()],
    cascade_limit: 2,
  )
}

fn apply(
  ctx: tazuna.ApplyContext(inventory.Data),
  event: Event,
) -> inventory.Data {
  let data = ctx.data
  case event {
    Restocked(sku, units) ->
      inventory.Data(
        ..data,
        stock: table.insert(data.stock, sku, on_hand(data, sku) + units),
      )
    StockReserved(order, lines) ->
      inventory.Data(
        stock: take(data.stock, lines),
        reservations: table.insert(data.reservations, order, lines),
      )
    StockReleased(order, lines) ->
      inventory.Data(
        stock: give_back(data.stock, lines),
        reservations: table.delete(data.reservations, order),
      )
    Picked(order) ->
      inventory.Data(
        ..data,
        reservations: table.delete(data.reservations, order),
      )
    OrderArrived(..)
    | OrderWithdrawn(..)
    | StockRefused(..)
    | DuplicateArrival(..) -> data
  }
}

fn on_hand(data: inventory.Data, sku: String) -> Int {
  case table.get(data.stock, sku) {
    Ok(units) -> units
    Error(Nil) -> 0
  }
}

fn take(
  stock: table.Table(String, Int),
  lines: bag.Bag(shared.Line),
) -> table.Table(String, Int) {
  table.map_values(stock, with: fn(sku, units) { units - wanted(lines, sku) })
}

/// Units of the SKU across the lines, which may name it more than once.
fn wanted(lines: bag.Bag(shared.Line), sku: String) -> Int {
  bag.sum(
    bag.filter(lines, keeping: fn(line) { line.sku == sku }),
    of: quantity,
  )
}

fn quantity(line: shared.Line) -> Int {
  line.quantity
}

fn give_back(
  stock: table.Table(String, Int),
  lines: bag.Bag(shared.Line),
) -> table.Table(String, Int) {
  table.map_values(stock, with: fn(sku, units) { units + wanted(lines, sku) })
}

pub fn restock() -> tazuna.Command(
  inventory.Data,
  Event,
  shared.Caller,
  Restock,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(shared.Staff, [shared.Warehouse]),
    validates: [
      tazuna.rule("sku_is_given", fn(payload: Restock) { payload.sku != "" }),
      tazuna.rule("units_are_1_to_1000", fn(payload: Restock) {
        payload.quantity >= 1 && payload.quantity <= 1000
      }),
    ],
    decide: fn(ctx) { Ok([Restocked(ctx.payload.sku, ctx.payload.quantity)]) },
    ensures: [
      tazuna.rule(
        "the_units_are_on_hand",
        fn(after: tazuna.After(inventory.Data, shared.Caller, Restock)) {
          on_hand(after.data, after.ctx.payload.sku)
          == on_hand(after.ctx.data, after.ctx.payload.sku)
          + after.ctx.payload.quantity
        },
      ),
    ],
  )
}

/// Reserves every line of the order, or rejects with the SKUs short of stock.
pub fn reserve() -> tazuna.Command(
  inventory.Data,
  Event,
  shared.Caller,
  ReserveRequest,
  Rejection,
  tazuna.OwnAllowed,
) {
  tazuna.command(
    callers: tazuna.own(),
    validates: [
      tazuna.rule("at_least_one_line", fn(payload: ReserveRequest) {
        bag.size(payload.lines) >= 1
      }),
    ],
    decide: fn(
      ctx: tazuna.CommandContext(inventory.Data, shared.Caller, ReserveRequest),
    ) {
      use <- tazuna.require(
        table.get(ctx.data.reservations, ctx.payload.order) == Error(Nil),
        or: AlreadyReserved,
      )
      let short = missing(ctx.data, ctx.payload.lines)
      use <- tazuna.require(bag.size(short) == 0, or: OutOfStock(short))
      Ok([StockReserved(ctx.payload.order, ctx.payload.lines)])
    },
    ensures: [
      tazuna.rule(
        "the_order_holds_its_lines",
        fn(after: tazuna.After(inventory.Data, shared.Caller, ReserveRequest)) {
          table.get(after.data.reservations, after.ctx.payload.order)
          == Ok(after.ctx.payload.lines)
        },
      ),
    ],
  )
}

fn missing(
  data: inventory.Data,
  lines: bag.Bag(shared.Line),
) -> bag.Bag(String) {
  bag.map(
    bag.filter(lines, keeping: fn(line) {
      on_hand(data, line.sku) < wanted(lines, line.sku)
    }),
    with: fn(line) { line.sku },
  )
}

pub fn release() -> tazuna.Command(
  inventory.Data,
  Event,
  shared.Caller,
  tazuna.Id,
  Rejection,
  tazuna.OwnAllowed,
) {
  tazuna.command(
    callers: tazuna.own(),
    validates: [],
    decide: fn(
      ctx: tazuna.CommandContext(inventory.Data, shared.Caller, tazuna.Id),
    ) {
      use lines <- table.lookup(
        ctx.data.reservations,
        ctx.payload,
        or: NotReserved,
      )
      Ok([StockReleased(ctx.payload, lines)])
    },
    ensures: [
      tazuna.rule(
        "the_reservation_is_gone",
        fn(after: tazuna.After(inventory.Data, shared.Caller, tazuna.Id)) {
          table.get(after.data.reservations, after.ctx.payload) == Error(Nil)
        },
      ),
    ],
  )
}

/// The warehouse takes a reserved order off the shelves to pack it.
pub fn pick() -> tazuna.Command(
  inventory.Data,
  Event,
  shared.Caller,
  tazuna.Id,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(shared.Warehouse, []),
    validates: [],
    decide: fn(
      ctx: tazuna.CommandContext(inventory.Data, shared.Caller, tazuna.Id),
    ) {
      use _lines <- table.lookup(
        ctx.data.reservations,
        ctx.payload,
        or: NotReserved,
      )
      Ok([Picked(ctx.payload)])
    },
    ensures: [
      tazuna.rule(
        "the_order_no_longer_holds_stock",
        fn(after: tazuna.After(inventory.Data, shared.Caller, tazuna.Id)) {
          table.get(after.data.reservations, after.ctx.payload) == Error(Nil)
        },
      ),
    ],
  )
}

pub fn stock_level() -> tazuna.Query(
  inventory.Data,
  shared.Caller,
  String,
  option.Option(Int),
  tazuna.OutsideOnly,
) {
  tazuna.query(
    callers: tazuna.outside(shared.Staff, [shared.Warehouse]),
    validates: [],
    resolve: fn(ctx: tazuna.QueryContext(inventory.Data, shared.Caller, String)) {
      case table.get(ctx.data.stock, ctx.payload) {
        Ok(units) -> option.Some(units)
        Error(Nil) -> option.None
      }
    },
  )
}

/// One instance per SKU stocked: staff are mailed when it drops under the
/// low mark.
fn low_stock() -> tazuna.Machine(inventory.Data, Event, String, Level) {
  tazuna.machine(
    name: "low_stock",
    instances: fn(data: inventory.Data) { table.keys(data.stock) },
    initial: Plenty,
    on: fn(ctx, _event) {
      let low = on_hand(ctx.data, ctx.key) < low_mark
      case ctx.state, low {
        Plenty, True -> tazuna.Enter(Low)
        Low, False -> tazuna.Enter(Plenty)
        _, _ -> tazuna.Stay
      }
    },
    timers: tazuna.no_timers(),
    entry: fn(ctx) {
      case ctx.state {
        Plenty -> []
        Low -> [
          tazuna.request_external_command(
            command: mailer.send(),
            payload: mailer.Mail(
              to: "stock@shop.example",
              subject: "Low stock: " <> ctx.key,
              body: "Reorder " <> ctx.key <> " soon.",
            ),
            on_response: fn(_response) { [] },
          ),
        ]
      }
    },
    invariants: [
      tazuna.rule(
        "low_means_under_the_mark",
        fn(ctx: tazuna.MachineContext(inventory.Data, String, Level)) {
          case ctx.state {
            Low -> on_hand(ctx.data, ctx.key) < low_mark
            Plenty -> True
          }
        },
      ),
    ],
  )
}

/// Reserves each arriving order and releases each withdrawn one.
fn allocate() -> tazuna.Reaction(inventory.Data, Event) {
  tazuna.reaction(
    name: "allocate",
    react: fn(ctx: tazuna.ReactionContext(inventory.Data), event) {
      case event {
        OrderArrived(placed) -> [
          tazuna.request_command(
            command: reserve(),
            payload: ReserveRequest(order: placed.order, lines: placed.lines),
            on_response: fn(response) {
              case response {
                Ok(Nil) -> []
                Error(OutOfStock(short)) -> [StockRefused(placed.order, short)]
                Error(AlreadyReserved) -> [DuplicateArrival(placed.order)]
                Error(NotReserved) -> []
              }
            },
          ),
        ]
        OrderWithdrawn(cancelled) ->
          case table.get(ctx.data.reservations, cancelled.order) {
            Ok(_lines) -> [
              tazuna.request_command(
                command: release(),
                payload: cancelled.order,
                on_response: fn(_response) { [] },
              ),
            ]
            Error(Nil) -> []
          }
        _ -> []
      }
    },
  )
}

fn invariants() -> List(tazuna.Rule(inventory.Data)) {
  [
    tazuna.rule("stock_is_never_negative", fn(data: inventory.Data) {
      table.all(data.stock, satisfying: fn(_sku, units) { units >= 0 })
    }),
    tazuna.rule("every_reservation_holds_a_line", fn(data: inventory.Data) {
      table.all(data.reservations, satisfying: fn(_order, lines) {
        bag.size(lines) >= 1
      })
    }),
  ]
}

fn an_arriving_order_is_answered_at_once() -> tazuna.Deadline(
  inventory.Data,
  Event,
) {
  tazuna.deadline(
    name: "an_arriving_order_is_answered_at_once",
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
    at: fn(_data, _trigger) { option.None },
  )
}

/// How far prove, explore and search look in this service.
pub fn scope() -> tazuna.Scope {
  tazuna.scope(
    service: service(),
    bounds: tazuna.bounds(max_items: 2, except: [
      tazuna.bound(
        of: tazuna.table_field(fn(data: inventory.Data) { data.stock }),
        max_items: 3,
      ),
      tazuna.bound(
        of: tazuna.table_field(fn(data: inventory.Data) { data.reservations }),
        max_items: 3,
      ),
    ]),
    explore: tazuna.explore(
      max_depth: 6,
      max_states: 3000,
      items_at_most: 2,
      advances: [],
      values: [
        // A restock's units take the values around the rule's limits, and 4 and 5,
        // as stock is low below 5; stock is never negative, so an order's lines,
        // and a reservation's, try -1, 0 and 1 units.
        tazuna.values(
          of: tazuna.command_input(restock()),
          ints: [4, 5],
          strings: ["", "MUG-01"],
          dates: [],
          outside_ids: 0,
        ),
        tazuna.values(
          of: tazuna.command_input(reserve()),
          ints: [-1, 0, 1],
          strings: ["MUG-01"],
          dates: [],
          outside_ids: 0,
        ),
        tazuna.values(
          of: tazuna.query_input(stock_level()),
          ints: [],
          strings: ["MUG-01"],
          dates: [],
          outside_ids: 0,
        ),
        tazuna.values(
          of: tazuna.topic_input(orders.order_placed_events()),
          ints: [-1, 0, 1],
          strings: ["MUG-01"],
          dates: [],
          outside_ids: 1,
        ),
        tazuna.values(
          of: tazuna.topic_input(orders.order_cancelled_events()),
          ints: [],
          strings: ["cancelled by customer"],
          dates: [],
          outside_ids: 1,
        ),
        tazuna.values(
          of: tazuna.command_input(pick()),
          ints: [],
          strings: [],
          dates: [],
          outside_ids: 1,
        ),
      ],
    ),
    search: tazuna.search(max_steps: 4),
  )
}

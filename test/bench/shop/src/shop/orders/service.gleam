//// Orders: customers place and cancel orders. An order waits for stock, then
//// for payment, then for delivery; an order not paid within 30 minutes is
//// cancelled. Orders learns prices from the catalog and outcomes from
//// inventory, payments and shipping through their events.

import gleam/option.{type Option, None, Some}
import shop/catalog.{type PriceChanged}
import shop/inventory.{type Reservation}
import shop/mailer
import shop/orders.{
  type Records, type Status, AwaitingPayment, AwaitingStock, Cancelled,
  Delivered, Order, Paid, Records, Returned,
}
import shop/payments.{type PaymentOutcome}
import shop/shared.{type Caller, type Line, Customer, Staff}
import shop/shipping.{type Delivery}
import tazuna.{
  type ApplyContext, type CommandContext, type Id, type QueryContext,
  type TimerContext,
}
import tazuna/bag.{type Bag}
import tazuna/duration
import tazuna/instant
import tazuna/string
import tazuna/table

pub type Event {
  Placed(
    order: Id,
    customer: String,
    email: String,
    address: String,
    lines: Bag(Line),
    total: Int,
  )
  Dropped(order: Id, reason: String)
  StockNews(reservation: Reservation)
  PaymentNews(outcome: PaymentOutcome)
  DeliveryNews(delivery: Delivery)
  PriceNews(change: PriceChanged)
}

pub type Rejection {
  StalePrice
  UnknownOrder
  TooLate
}

pub type NewOrder {
  NewOrder(customer: String, email: String, address: String, lines: Bag(Line))
}

pub type Cancellation {
  Cancellation(order: Id, reason: String)
}

pub type Deadline {
  Open
  Expired
}

pub fn service() -> tazuna.Service(Records) {
  tazuna.service(
    name: "orders",
    initial: Records(orders: table.new(), prices: table.new()),
    apply: apply,
    declarations: [
      tazuna.declare_command(place_order()),
      tazuna.declare_command(cancel_order()),
      tazuna.declare_command(cancel_for()),
      tazuna.declare_query(order_status()),
      tazuna.declare_query(open_orders()),
      tazuna.declare_source(orders.order_placed_events()),
      tazuna.declare_source(orders.order_cancelled_events()),
    ],
    subscriptions: [
      tazuna.subscribe(to: inventory.reservation_events(), wrap: StockNews),
      tazuna.subscribe(to: payments.payment_outcome_events(), wrap: PaymentNews),
      tazuna.subscribe(to: shipping.delivery_events(), wrap: DeliveryNews),
      tazuna.subscribe(to: catalog.price_changed_events(), wrap: PriceNews),
    ],
    machines: [tazuna.any_machine(payment_deadline())],
    reactions: [follow_up()],
    invariants: invariants(),
    responses: [a_placed_order_is_paid_or_cancelled_within_30_minutes()],
    cascade: 2,
    scenarios: [an_order_is_paid(), an_unpaid_order_expires()],
  )
}

fn apply(ctx: ApplyContext(Records), event: Event) -> Records {
  let records = ctx.records
  case event {
    Placed(order, customer, email, address, lines, total) ->
      Records(
        ..records,
        orders: table.insert(
          records.orders,
          order,
          Order(
            customer: customer,
            email: email,
            address: address,
            lines: lines,
            total: total,
            status: AwaitingStock,
            pay_by: instant.add(ctx.now, duration.minutes(30)),
          ),
        ),
      )
    Dropped(order, _reason) -> set_status(records, order, Cancelled)
    StockNews(inventory.Reserved(order)) ->
      advance(records, order, AwaitingStock, AwaitingPayment)
    StockNews(inventory.Unavailable(..)) -> records
    PaymentNews(payments.ChargeCaptured(order, _amount)) ->
      advance(records, order, AwaitingPayment, Paid)
    PaymentNews(payments.ChargeDeclined(..)) -> records
    PaymentNews(payments.ChargeRefunded(..)) -> records
    DeliveryNews(shipping.ParcelDelivered(order)) ->
      advance(records, order, Paid, Delivered)
    DeliveryNews(shipping.ParcelReturned(order)) ->
      advance(records, order, Paid, Returned)
    PriceNews(catalog.PriceChanged(sku, price)) ->
      Records(..records, prices: table.insert(records.prices, sku, price))
  }
}

fn set_status(records: Records, order: Id, status: Status) -> Records {
  case table.get(records.orders, order) {
    Ok(found) ->
      Records(
        ..records,
        orders: table.insert(
          records.orders,
          order,
          Order(..found, status: status),
        ),
      )
    Error(Nil) -> records
  }
}

/// Moves the order on only from the status the news is about, so late or
/// repeated news leaves it alone.
fn advance(records: Records, order: Id, from: Status, to: Status) -> Records {
  case table.get(records.orders, order) {
    Ok(found) if found.status == from -> set_status(records, order, to)
    _ -> records
  }
}

pub fn place_order() -> tazuna.Command(
  Records,
  Event,
  Caller,
  NewOrder,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "place order",
    callers: tazuna.outside(Customer, []),
    accepts: [
      tazuna.rule("customer is named", fn(input: NewOrder) {
        input.customer != ""
      }),
      tazuna.rule("email is given", fn(input: NewOrder) {
        string.length(input.email) >= 3
      }),
      tazuna.rule("address is given", fn(input: NewOrder) {
        input.address != ""
      }),
      tazuna.rule("at least one line", fn(input: NewOrder) {
        bag.size(input.lines) >= 1
      }),
      tazuna.rule("1 to 10 of each product", fn(input: NewOrder) {
        bag.all(input.lines, satisfying: fn(line) {
          line.quantity >= 1 && line.quantity <= 10
        })
      }),
      tazuna.rule("prices are positive", fn(input: NewOrder) {
        bag.all(input.lines, satisfying: fn(line) { line.unit_price > 0 })
      }),
    ],
    decide: fn(ctx: CommandContext(Records, Caller, NewOrder)) {
      use <- tazuna.require(
        bag.all(ctx.input.lines, satisfying: fn(line) {
          table.get(ctx.records.prices, line.sku) == Ok(line.unit_price)
        }),
        or: StalePrice,
      )
      Ok([
        Placed(
          order: new_order(ctx.fresh),
          customer: ctx.input.customer,
          email: ctx.input.email,
          address: ctx.input.address,
          lines: ctx.input.lines,
          total: bag.sum(ctx.input.lines, of: line_total),
        ),
      ])
    },
    ensures: [
      tazuna.rule(
        "the order waits for stock",
        fn(after: tazuna.After(Records, Caller, NewOrder)) {
          case table.get(after.records.orders, new_order(after.ctx.fresh)) {
            Ok(order) -> order.status == AwaitingStock
            Error(Nil) -> False
          }
        },
      ),
    ],
  )
}

fn line_total(line: Line) -> Int {
  line.quantity * line.unit_price
}

pub fn cancel_order() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Id,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "cancel order",
    callers: tazuna.outside(Customer, [Staff]),
    accepts: [],
    decide: fn(ctx: CommandContext(Records, Caller, Id)) {
      use order <- table.lookup(ctx.records.orders, ctx.input, or: UnknownOrder)
      use <- tazuna.require(cancellable(order.status), or: TooLate)
      let reason = case ctx.caller {
        tazuna.Outside(Staff) -> "cancelled by staff"
        _ -> "cancelled by customer"
      }
      Ok([Dropped(ctx.input, reason)])
    },
    ensures: [
      tazuna.rule(
        "the order is cancelled",
        fn(after: tazuna.After(Records, Caller, Id)) {
          case table.get(after.records.orders, after.ctx.input) {
            Ok(order) -> order.status == Cancelled
            Error(Nil) -> False
          }
        },
      ),
    ],
  )
}

fn cancellable(status: Status) -> Bool {
  open(status) || status == Paid
}

fn open(status: Status) -> Bool {
  status == AwaitingStock || status == AwaitingPayment
}

/// The service cancels an order itself when stock or payment fails or the
/// payment deadline passes.
pub fn cancel_for() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Cancellation,
  Rejection,
  tazuna.Sendable,
) {
  tazuna.command(
    name: "cancel for",
    callers: tazuna.own(),
    accepts: [
      tazuna.rule("a reason is given", fn(input: Cancellation) {
        input.reason != ""
      }),
    ],
    decide: fn(ctx: CommandContext(Records, Caller, Cancellation)) {
      use order <- table.lookup(
        ctx.records.orders,
        ctx.input.order,
        or: UnknownOrder,
      )
      use <- tazuna.require(open(order.status), or: TooLate)
      Ok([Dropped(ctx.input.order, ctx.input.reason)])
    },
    ensures: [],
  )
}

pub fn order_status() -> tazuna.Query(
  Records,
  Caller,
  Id,
  Option(Status),
  tazuna.OutsideOnly,
) {
  tazuna.query(
    name: "order status",
    callers: tazuna.outside(Customer, [Staff]),
    accepts: [],
    resolve: fn(ctx: QueryContext(Records, Caller, Id)) {
      case table.get(ctx.records.orders, ctx.input) {
        Ok(order) -> Some(order.status)
        Error(Nil) -> None
      }
    },
  )
}

/// How many of a customer's orders are still waiting for stock or payment.
pub fn open_orders() -> tazuna.Query(
  Records,
  Caller,
  String,
  Int,
  tazuna.OutsideOnly,
) {
  tazuna.query(
    name: "open orders",
    callers: tazuna.outside(Customer, [Staff]),
    accepts: [
      tazuna.rule("customer is named", fn(customer: String) { customer != "" }),
    ],
    resolve: fn(ctx: QueryContext(Records, Caller, String)) {
      table.count(ctx.records.orders, where: fn(_id, order) {
        order.customer == ctx.input && open(order.status)
      })
    },
  )
}

/// One instance per order waiting for stock or payment: at its pay-by time,
/// the order is cancelled.
fn payment_deadline() -> tazuna.Machine(Records, Event, Id, Deadline) {
  tazuna.machine(
    name: "payment deadline",
    instances: fn(records: Records) {
      table.keys(
        table.filter(records.orders, keeping: fn(_id, order) {
          open(order.status)
        }),
      )
    },
    initial: Open,
    on: fn(_ctx, _event) { tazuna.Stay },
    timers: tazuna.timers(
      due: fn(ctx: TimerContext(Records, Id, Deadline)) {
        case ctx.state, table.get(ctx.records.orders, ctx.key) {
          Open, Ok(order) ->
            Some(tazuna.Timer(at: order.pay_by, enter: Expired))
          _, _ -> None
        }
      },
      firing: tazuna.late_by_at_most(duration.milliseconds(0)),
    ),
    effect: fn(ctx) {
      case ctx.state {
        Open -> []
        Expired -> [
          tazuna.send_command(
            command: cancel_for(),
            input: Cancellation(order: ctx.key, reason: "not paid in time"),
            on_answer: fn(_answer) { [] },
          ),
        ]
      }
    },
    invariants: [
      tazuna.rule(
        "an expired order is already cancelled",
        fn(ctx: tazuna.MachineContext(Records, Id, Deadline)) {
          ctx.state == Open
        },
      ),
    ],
  )
}

/// Mails the customer about their order, and cancels an order whose stock or
/// payment failed.
fn follow_up() -> tazuna.Reaction(Records, Event) {
  tazuna.reaction(name: "follow up", react: fn(ctx, event) {
    case event {
      Placed(order:, ..) -> mail_for(ctx.records, order, "received")
      Dropped(order:, ..) -> mail_for(ctx.records, order, "cancelled")
      StockNews(inventory.Unavailable(order, _missing)) -> [
        tazuna.send_command(
          command: cancel_for(),
          input: Cancellation(order: order, reason: "out of stock"),
          on_answer: fn(_answer) { [] },
        ),
      ]
      PaymentNews(payments.ChargeDeclined(order, reason)) -> [
        tazuna.send_command(
          command: cancel_for(),
          input: Cancellation(
            order: order,
            reason: "payment declined: " <> reason,
          ),
          on_answer: fn(_answer) { [] },
        ),
      ]
      DeliveryNews(shipping.ParcelDelivered(order)) ->
        mail_for(ctx.records, order, "delivered")
      _ -> []
    }
  })
}

fn mail_for(
  records: Records,
  order: Id,
  subject: String,
) -> List(tazuna.Effect(Event)) {
  case table.get(records.orders, order) {
    Ok(found) -> [
      tazuna.request_command(
        command: mailer.send(),
        input: mailer.Mail(
          to: found.email,
          subject: subject,
          body: "Hello " <> found.customer <> ", your order: " <> subject,
        ),
        on_answer: fn(_answer) { [] },
      ),
    ]
    Error(Nil) -> []
  }
}

fn invariants() -> List(tazuna.Rule(Records)) {
  [
    tazuna.rule("every order has a line", fn(records: Records) {
      table.all(records.orders, satisfying: fn(_id, order) {
        bag.size(order.lines) >= 1
      })
    }),
    tazuna.rule("every total is the sum of its lines", fn(records: Records) {
      table.all(records.orders, satisfying: fn(_id, order) {
        order.total == bag.sum(order.lines, of: line_total)
      })
    }),
    tazuna.rule("every total is positive", fn(records: Records) {
      table.all(records.orders, satisfying: fn(_id, order) { order.total > 0 })
    }),
    tazuna.rule("every known price is positive", fn(records: Records) {
      table.all(records.prices, satisfying: fn(_sku, price) { price > 0 })
    }),
  ]
}

fn a_placed_order_is_paid_or_cancelled_within_30_minutes() -> tazuna.Response(
  Records,
  Event,
) {
  tazuna.response(
    name: "a placed order is paid or cancelled within 30 minutes",
    after: fn(event) {
      case event {
        Placed(..) -> True
        _ -> False
      }
    },
    then: fn(trigger, event) {
      case trigger, event {
        Placed(order:, ..), PaymentNews(payments.ChargeCaptured(paid, _)) ->
          paid == order
        Placed(order:, ..), Dropped(order: cancelled, ..) -> cancelled == order
        _, _ -> False
      }
    },
    within: duration.minutes(30),
    deadline: fn(records: Records, trigger) {
      case trigger {
        Placed(order:, ..) ->
          case table.get(records.orders, order) {
            Ok(found) if found.status == AwaitingStock -> Some(found.pay_by)
            Ok(found) if found.status == AwaitingPayment -> Some(found.pay_by)
            _ -> None
          }
        _ -> None
      }
    },
  )
}

fn an_order_is_paid() -> tazuna.Scenario(Records, Event, Caller) {
  tazuna.scenario(
    name: "an order is paid",
    first: tazuna.step_command(
      command: place_order(),
      caller: Customer,
      input: an_order(),
    ),
    others: [
      tazuna.step_event(
        source: catalog.price_changed_events(),
        value: catalog.PriceChanged(sku: "MUG-01", price: 1800),
      ),
      {
        use placed <- tazuna.step_command_then(
          command: place_order(),
          caller: Customer,
          input: an_order(),
        )
        let order = new_order(placed)
        [
          tazuna.step_answer_command(
            command: mailer.send(),
            requester: tazuna.from_reaction(reaction: follow_up()),
            with: Ok(Nil),
          ),
          tazuna.step_event(
            source: inventory.reservation_events(),
            value: inventory.Reserved(order),
          ),
          tazuna.step_event(
            source: payments.payment_outcome_events(),
            value: payments.ChargeCaptured(order, 3600),
          ),
          tazuna.step_query(
            query: order_status(),
            caller: Customer,
            input: order,
          ),
          tazuna.step_wait(for: duration.minutes(30)),
          tazuna.step_command(
            command: cancel_order(),
            caller: Staff,
            input: order,
          ),
        ]
      },
    ],
  )
}

fn an_order() -> NewOrder {
  NewOrder(
    customer: "Aiko",
    email: "aiko@example.com",
    address: "1-2-3 Shibuya, Tokyo",
    lines: bag.from_list([mug()]),
  )
}

fn mug() -> Line {
  shared.Line(sku: "MUG-01", quantity: 2, unit_price: 1800)
}

fn an_unpaid_order_expires() -> tazuna.Scenario(Records, Event, Caller) {
  tazuna.scenario(
    name: "an unpaid order expires",
    first: tazuna.step_event(
      source: catalog.price_changed_events(),
      value: catalog.PriceChanged(sku: "MUG-01", price: 1800),
    ),
    others: [
      tazuna.step_command(
        command: place_order(),
        caller: Customer,
        input: an_order(),
      ),
      tazuna.step_wait(for: duration.minutes(30)),
      tazuna.step_query(query: open_orders(), caller: Customer, input: "Aiko"),
    ],
  )
}

/// How far prove, explore and search look in this service.
pub fn scope() -> tazuna.Scope {
  tazuna.scope(
    service: service(),
    bounds: tazuna.bounds(at_most: 2, except: [
      tazuna.bound(
        of: tazuna.table_field(fn(records: Records) { records.orders }),
        at_most: 3,
      ),
      tazuna.bound(
        of: tazuna.table_field(fn(records: Records) { records.prices }),
        at_most: 3,
      ),
    ]),
    explore: tazuna.explore(
      depth: 6,
      states: 1000,
      items_at_most: 2,
      waits: [],
      values: [
        // A line's units and price take the values around the rules' limits. One
        // string serves as SKU, customer, email and address, and "" as the
        // missing email and the unnamed customer. A cancellation's reason is given
        // or "".
        tazuna.values(
          of: tazuna.command_input(place_order()),
          ints: [],
          strings: ["", "MUG-01"],
          dates: [],
          outside_ids: 0,
        ),
        tazuna.values(
          of: tazuna.query_input(open_orders()),
          ints: [],
          strings: ["MUG-01"],
          dates: [],
          outside_ids: 0,
        ),
        tazuna.values(
          of: tazuna.command_input(cancel_for()),
          ints: [],
          strings: ["", "cancelled by customer"],
          dates: [],
          outside_ids: 0,
        ),
        tazuna.values(
          of: tazuna.source_input(catalog.price_changed_events()),
          ints: [0, 1],
          strings: ["MUG-01"],
          dates: [],
          outside_ids: 0,
        ),
        tazuna.values(
          of: tazuna.source_input(inventory.reservation_events()),
          ints: [],
          strings: ["MUG-01"],
          dates: [],
          outside_ids: 1,
        ),
        tazuna.values(
          of: tazuna.source_input(payments.payment_outcome_events()),
          ints: [1],
          strings: ["declined"],
          dates: [],
          outside_ids: 1,
        ),
        tazuna.values(
          of: tazuna.command_input(cancel_order()),
          ints: [],
          strings: [],
          dates: [],
          outside_ids: 1,
        ),
        tazuna.values(
          of: tazuna.query_input(order_status()),
          ints: [],
          strings: [],
          dates: [],
          outside_ids: 1,
        ),
        tazuna.values(
          of: tazuna.source_input(shipping.delivery_events()),
          ints: [],
          strings: [],
          dates: [],
          outside_ids: 1,
        ),
      ],
    ),
    search: tazuna.search(steps: 4),
  )
}

fn new_order(fresh: tazuna.Fresh) -> Id {
  tazuna.fresh(fresh, "order")
}

//// Orders: customers place and cancel orders. An order waits for stock, then
//// for payment, then for delivery; an order not paid within 30 minutes is
//// cancelled. Orders learns prices from the catalog and outcomes from
//// inventory, payments and shipping through their events.

import gleam/option
import shop/catalog
import shop/inventory
import shop/mailer
import shop/orders
import shop/payments
import shop/shared
import shop/shipping
import tazuna
import tazuna/bag
import tazuna/duration
import tazuna/instant
import tazuna/string
import tazuna/table

pub type Event {
  Placed(
    order: tazuna.Id,
    customer: String,
    email: String,
    address: String,
    lines: bag.Bag(shared.Line),
    total: Int,
  )
  Dropped(order: tazuna.Id, reason: String)
  StockNews(reservation: inventory.Reservation)
  PaymentNews(outcome: payments.PaymentOutcome)
  DeliveryNews(delivery: shipping.Delivery)
  PriceNews(change: catalog.PriceChanged)
}

pub type Rejection {
  StalePrice
  UnknownOrder
  TooLate
}

pub type NewOrder {
  NewOrder(
    customer: String,
    email: String,
    address: String,
    lines: bag.Bag(shared.Line),
  )
}

pub type Cancellation {
  Cancellation(order: tazuna.Id, reason: String)
}

pub type Deadline {
  Open
  Expired
}

pub fn service() -> tazuna.Service(orders.Data) {
  tazuna.service(
    name: "orders",
    initial: orders.Data(orders: table.new(), prices: table.new()),
    apply: apply,
    declarations: [
      tazuna.declare_command(place_order()),
      tazuna.declare_command(cancel_order()),
      tazuna.declare_command(cancel_for()),
      tazuna.declare_query(order_status()),
      tazuna.declare_query(open_orders()),
      tazuna.declare_topic(orders.order_placed_events()),
      tazuna.declare_topic(orders.order_cancelled_events()),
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
    deadlines: [a_placed_order_is_paid_or_cancelled_within_30_minutes()],
    cascade_limit: 2,
  )
}

fn apply(ctx: tazuna.ApplyContext(orders.Data), event: Event) -> orders.Data {
  let data = ctx.data
  case event {
    Placed(order, customer, email, address, lines, total) ->
      orders.Data(
        ..data,
        orders: table.insert(
          data.orders,
          order,
          orders.Order(
            customer: customer,
            email: email,
            address: address,
            lines: lines,
            total: total,
            status: orders.AwaitingStock,
            pay_by: instant.add(ctx.now, duration.minutes(30)),
          ),
        ),
      )
    Dropped(order, _reason) -> set_status(data, order, orders.Cancelled)
    StockNews(inventory.Reserved(order)) ->
      advance(data, order, orders.AwaitingStock, orders.AwaitingPayment)
    StockNews(inventory.Unavailable(..)) -> data
    PaymentNews(payments.ChargeCaptured(order, _amount)) ->
      advance(data, order, orders.AwaitingPayment, orders.Paid)
    PaymentNews(payments.ChargeDeclined(..)) -> data
    PaymentNews(payments.ChargeRefunded(..)) -> data
    DeliveryNews(shipping.ParcelDelivered(order)) ->
      advance(data, order, orders.Paid, orders.Delivered)
    DeliveryNews(shipping.ParcelReturned(order)) ->
      advance(data, order, orders.Paid, orders.Returned)
    PriceNews(catalog.PriceChanged(sku, price)) ->
      orders.Data(..data, prices: table.insert(data.prices, sku, price))
  }
}

fn set_status(
  data: orders.Data,
  order: tazuna.Id,
  status: orders.Status,
) -> orders.Data {
  case table.get(data.orders, order) {
    Ok(found) ->
      orders.Data(
        ..data,
        orders: table.insert(
          data.orders,
          order,
          orders.Order(..found, status: status),
        ),
      )
    Error(Nil) -> data
  }
}

/// Moves the order on only from the status the news is about, so late or
/// repeated news leaves it alone.
fn advance(
  data: orders.Data,
  order: tazuna.Id,
  from: orders.Status,
  to: orders.Status,
) -> orders.Data {
  case table.get(data.orders, order) {
    Ok(found) if found.status == from -> set_status(data, order, to)
    _ -> data
  }
}

pub fn place_order() -> tazuna.Command(
  orders.Data,
  Event,
  shared.Caller,
  NewOrder,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(shared.Customer, []),
    validates: [
      tazuna.rule("customer_is_named", fn(payload: NewOrder) {
        payload.customer != ""
      }),
      tazuna.rule("email_is_given", fn(payload: NewOrder) {
        string.length(payload.email) >= 3
      }),
      tazuna.rule("address_is_given", fn(payload: NewOrder) {
        payload.address != ""
      }),
      tazuna.rule("at_least_one_line", fn(payload: NewOrder) {
        bag.size(payload.lines) >= 1
      }),
      tazuna.rule("each_product_is_1_to_10", fn(payload: NewOrder) {
        bag.all(payload.lines, satisfying: fn(line) {
          line.quantity >= 1 && line.quantity <= 10
        })
      }),
      tazuna.rule("prices_are_positive", fn(payload: NewOrder) {
        bag.all(payload.lines, satisfying: fn(line) { line.unit_price > 0 })
      }),
    ],
    decide: fn(ctx: tazuna.CommandContext(orders.Data, shared.Caller, NewOrder)) {
      use <- tazuna.require(
        bag.all(ctx.payload.lines, satisfying: fn(line) {
          table.get(ctx.data.prices, line.sku) == Ok(line.unit_price)
        }),
        or: StalePrice,
      )
      Ok([
        Placed(
          order: new_order(ctx.fresh),
          customer: ctx.payload.customer,
          email: ctx.payload.email,
          address: ctx.payload.address,
          lines: ctx.payload.lines,
          total: bag.sum(ctx.payload.lines, of: line_total),
        ),
      ])
    },
    ensures: [
      tazuna.rule(
        "the_order_waits_for_stock",
        fn(after: tazuna.After(orders.Data, shared.Caller, NewOrder)) {
          case table.get(after.data.orders, new_order(after.ctx.fresh)) {
            Ok(order) -> order.status == orders.AwaitingStock
            Error(Nil) -> False
          }
        },
      ),
    ],
  )
}

fn line_total(line: shared.Line) -> Int {
  line.quantity * line.unit_price
}

pub fn cancel_order() -> tazuna.Command(
  orders.Data,
  Event,
  shared.Caller,
  tazuna.Id,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(shared.Customer, [shared.Staff]),
    validates: [],
    decide: fn(
      ctx: tazuna.CommandContext(orders.Data, shared.Caller, tazuna.Id),
    ) {
      use order <- table.lookup(ctx.data.orders, ctx.payload, or: UnknownOrder)
      use <- tazuna.require(cancellable(order.status), or: TooLate)
      let reason = case ctx.caller {
        tazuna.Outside(shared.Staff) -> "cancelled by staff"
        _ -> "cancelled by customer"
      }
      Ok([Dropped(ctx.payload, reason)])
    },
    ensures: [
      tazuna.rule(
        "the_order_is_cancelled",
        fn(after: tazuna.After(orders.Data, shared.Caller, tazuna.Id)) {
          case table.get(after.data.orders, after.ctx.payload) {
            Ok(order) -> order.status == orders.Cancelled
            Error(Nil) -> False
          }
        },
      ),
    ],
  )
}

fn cancellable(status: orders.Status) -> Bool {
  open(status) || status == orders.Paid
}

fn open(status: orders.Status) -> Bool {
  status == orders.AwaitingStock || status == orders.AwaitingPayment
}

/// The service cancels an order itself when stock or payment fails or the
/// payment deadline passes.
pub fn cancel_for() -> tazuna.Command(
  orders.Data,
  Event,
  shared.Caller,
  Cancellation,
  Rejection,
  tazuna.OwnAllowed,
) {
  tazuna.command(
    callers: tazuna.own(),
    validates: [
      tazuna.rule("a_reason_is_given", fn(payload: Cancellation) {
        payload.reason != ""
      }),
    ],
    decide: fn(
      ctx: tazuna.CommandContext(orders.Data, shared.Caller, Cancellation),
    ) {
      use order <- table.lookup(
        ctx.data.orders,
        ctx.payload.order,
        or: UnknownOrder,
      )
      use <- tazuna.require(open(order.status), or: TooLate)
      Ok([Dropped(ctx.payload.order, ctx.payload.reason)])
    },
    ensures: [],
  )
}

pub fn order_status() -> tazuna.Query(
  orders.Data,
  shared.Caller,
  tazuna.Id,
  option.Option(orders.Status),
  tazuna.OutsideOnly,
) {
  tazuna.query(
    callers: tazuna.outside(shared.Customer, [shared.Staff]),
    validates: [],
    resolve: fn(ctx: tazuna.QueryContext(orders.Data, shared.Caller, tazuna.Id)) {
      case table.get(ctx.data.orders, ctx.payload) {
        Ok(order) -> option.Some(order.status)
        Error(Nil) -> option.None
      }
    },
  )
}

/// How many of a customer's orders are still waiting for stock or payment.
pub fn open_orders() -> tazuna.Query(
  orders.Data,
  shared.Caller,
  String,
  Int,
  tazuna.OutsideOnly,
) {
  tazuna.query(
    callers: tazuna.outside(shared.Customer, [shared.Staff]),
    validates: [
      tazuna.rule("customer_is_named", fn(customer: String) { customer != "" }),
    ],
    resolve: fn(ctx: tazuna.QueryContext(orders.Data, shared.Caller, String)) {
      table.count(ctx.data.orders, where: fn(_id, order) {
        order.customer == ctx.payload && open(order.status)
      })
    },
  )
}

/// One instance per order waiting for stock or payment: at its pay-by time,
/// the order is cancelled.
fn payment_deadline() -> tazuna.Machine(orders.Data, Event, tazuna.Id, Deadline) {
  tazuna.machine(
    name: "payment_deadline",
    instances: fn(data: orders.Data) {
      table.keys(
        table.filter(data.orders, keeping: fn(_id, order) { open(order.status) }),
      )
    },
    initial: Open,
    on: fn(_ctx, _event) { tazuna.Stay },
    timers: tazuna.timers(
      due: fn(ctx: tazuna.TimerContext(orders.Data, tazuna.Id, Deadline)) {
        case ctx.state, table.get(ctx.data.orders, ctx.key) {
          Open, Ok(order) ->
            option.Some(tazuna.Timer(at: order.pay_by, enter: Expired))
          _, _ -> option.None
        }
      },
      lateness: tazuna.late_by_at_most(duration.milliseconds(0)),
    ),
    entry: fn(ctx) {
      case ctx.state {
        Open -> []
        Expired -> [
          tazuna.request_command(
            command: cancel_for(),
            payload: Cancellation(order: ctx.key, reason: "not paid in time"),
            on_response: fn(_response) { [] },
          ),
        ]
      }
    },
    invariants: [
      tazuna.rule(
        "an_expired_order_is_already_cancelled",
        fn(ctx: tazuna.MachineContext(orders.Data, tazuna.Id, Deadline)) {
          ctx.state == Open
        },
      ),
    ],
  )
}

/// Mails the customer about their order, and cancels an order whose stock or
/// payment failed.
fn follow_up() -> tazuna.Reaction(orders.Data, Event) {
  tazuna.reaction(name: "follow_up", react: fn(ctx, event) {
    case event {
      Placed(order:, ..) -> mail_for(ctx.data, order, "received")
      Dropped(order:, ..) -> mail_for(ctx.data, order, "cancelled")
      StockNews(inventory.Unavailable(order, _missing)) -> [
        tazuna.request_command(
          command: cancel_for(),
          payload: Cancellation(order: order, reason: "out of stock"),
          on_response: fn(_response) { [] },
        ),
      ]
      PaymentNews(payments.ChargeDeclined(order, reason)) -> [
        tazuna.request_command(
          command: cancel_for(),
          payload: Cancellation(
            order: order,
            reason: "payment declined: " <> reason,
          ),
          on_response: fn(_response) { [] },
        ),
      ]
      DeliveryNews(shipping.ParcelDelivered(order)) ->
        mail_for(ctx.data, order, "delivered")
      _ -> []
    }
  })
}

fn mail_for(
  data: orders.Data,
  order: tazuna.Id,
  subject: String,
) -> List(tazuna.Request(Event)) {
  case table.get(data.orders, order) {
    Ok(found) -> [
      tazuna.request_external_command(
        command: mailer.send(),
        payload: mailer.Mail(
          to: found.email,
          subject: subject,
          body: "Hello " <> found.customer <> ", your order: " <> subject,
        ),
        on_response: fn(_response) { [] },
      ),
    ]
    Error(Nil) -> []
  }
}

fn invariants() -> List(tazuna.Rule(orders.Data)) {
  [
    tazuna.rule("every_order_has_a_line", fn(data: orders.Data) {
      table.all(data.orders, satisfying: fn(_id, order) {
        bag.size(order.lines) >= 1
      })
    }),
    tazuna.rule("every_total_is_the_sum_of_its_lines", fn(data: orders.Data) {
      table.all(data.orders, satisfying: fn(_id, order) {
        order.total == bag.sum(order.lines, of: line_total)
      })
    }),
    tazuna.rule("every_total_is_positive", fn(data: orders.Data) {
      table.all(data.orders, satisfying: fn(_id, order) { order.total > 0 })
    }),
    tazuna.rule("every_known_price_is_positive", fn(data: orders.Data) {
      table.all(data.prices, satisfying: fn(_sku, price) { price > 0 })
    }),
  ]
}

fn a_placed_order_is_paid_or_cancelled_within_30_minutes() -> tazuna.Deadline(
  orders.Data,
  Event,
) {
  tazuna.deadline(
    name: "a_placed_order_is_paid_or_cancelled_within_30_minutes",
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
    at: fn(data: orders.Data, trigger) {
      case trigger {
        Placed(order:, ..) ->
          case table.get(data.orders, order) {
            Ok(found) if found.status == orders.AwaitingStock ->
              option.Some(found.pay_by)
            Ok(found) if found.status == orders.AwaitingPayment ->
              option.Some(found.pay_by)
            _ -> option.None
          }
        _ -> option.None
      }
    },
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

fn mug() -> shared.Line {
  shared.Line(sku: "MUG-01", quantity: 2, unit_price: 1800)
}

/// How far prove, explore and search look in this service.
pub fn scope() -> tazuna.Scope {
  tazuna.scope(
    service: service(),
    bounds: tazuna.bounds(max_items: 2, except: [
      tazuna.bound(
        of: tazuna.table_field(fn(data: orders.Data) { data.orders }),
        max_items: 3,
      ),
      tazuna.bound(
        of: tazuna.table_field(fn(data: orders.Data) { data.prices }),
        max_items: 3,
      ),
    ]),
    explore: tazuna.explore(
      max_depth: 6,
      max_states: 1000,
      items_at_most: 2,
      advances: [],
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
          of: tazuna.topic_input(catalog.price_changed_events()),
          ints: [0, 1],
          strings: ["MUG-01"],
          dates: [],
          outside_ids: 0,
        ),
        tazuna.values(
          of: tazuna.topic_input(inventory.reservation_events()),
          ints: [],
          strings: ["MUG-01"],
          dates: [],
          outside_ids: 1,
        ),
        tazuna.values(
          of: tazuna.topic_input(payments.payment_outcome_events()),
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
          of: tazuna.topic_input(shipping.delivery_events()),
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

fn new_order(fresh: tazuna.Fresh) -> tazuna.Id {
  tazuna.fresh(fresh, "order")
}

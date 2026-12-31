//// Orders: customers place and cancel orders. An order waits for stock, then
//// for payment, then for delivery; one not paid within 30 minutes is
//// cancelled. Prices come from the catalog, outcomes from inventory, payments
//// and shipping.

import gleam/option.{type Option, None, Some}
import shop/catalog.{type PriceChanged}
import shop/inventory.{type Reservation, Reserved, Unavailable}
import shop/mailer.{type Mail, Mail}
import shop/orders.{
  type OrderCancelled, type OrderPlaced, OrderCancelled, OrderPlaced,
}
import shop/payments.{
  type PaymentOutcome, ChargeCaptured, ChargeDeclined, ChargeRefunded,
}
import shop/shared.{type Caller, type Line, Customer, Staff, refuse}
import shop/shipping.{type Delivery, ParcelDelivered, ParcelReturned}
import tazuna.{
  type Ask, type Change, type Deadline, type Id, type Input, type Output,
  type OwnPast, type Past, type Row, type Rule, type Service, type Step, AtMost,
  NoLimit,
}
import tazuna/bag.{type Bag}
import tazuna/duration
import tazuna/instant.{type Instant}
import tazuna/string
import tazuna/table.{type Table}

/// Orders by id, and the catalog's current price per SKU in cents.
pub type Data {
  Data(orders: Table(Id, Order), prices: Table(String, Int))
}

pub type Order {
  Order(
    customer: String,
    email: String,
    address: String,
    lines: Bag(Line),
    total: Int,
    status: Status,
    pay_by: Instant,
  )
}

pub type Status {
  AwaitingStock
  AwaitingPayment
  Paid
  Delivered
  Returned
  Cancelled
}

pub type Event {
  Placed(
    order: Id,
    customer: String,
    email: String,
    address: String,
    lines: Bag(Line),
    total: Int,
    pay_by: Instant,
  )
  Dropped(order: Id, customer: String, email: String, reason: String)
  StockWasReserved(order: Id)
  WasPaid(order: Id)
  WasDelivered(order: Id, customer: String, email: String)
  WasReturned(order: Id)
  PriceHeard(sku: String, price: Int)
}

pub type Refusal {
  StalePrice
  UnknownOrder
  TooLate
}

pub fn service() -> Service {
  tazuna.service(
    "orders",
    start: Data(orders: table.new(), prices: table.new()),
    apply: apply,
    inputs: [
      place_order(),
      cancel_order(),
      hear_reservation(),
      hear_payment(),
      hear_delivery(),
      hear_price(),
      not_paid_in_time(),
      order_status(),
      open_orders(),
    ],
    outputs: [tell_placed(), tell_cancelled(), mail_customer()],
    always: [
      every_order_has_a_line(),
      every_total_is_the_sum_of_its_lines(),
      every_total_is_positive(),
      every_known_price_is_positive(),
      each_order_placed_is_open_paid_or_cancelled(),
    ],
    deadlines: [],
    own_deadlines: [a_placed_order_is_paid_or_cancelled_within_30_minutes()],
  )
}

fn apply(data: Data, event: Event) -> Data {
  case event {
    Placed(order:, customer:, email:, address:, lines:, total:, pay_by:) -> {
      let status = AwaitingStock
      let new =
        Order(customer:, email:, address:, lines:, total:, status:, pay_by:)
      Data(..data, orders: table.insert(data.orders, order, new))
    }
    Dropped(order:, ..) -> set_status(data, order, Cancelled)
    StockWasReserved(order:) -> set_status(data, order, AwaitingPayment)
    WasPaid(order:) -> set_status(data, order, Paid)
    WasDelivered(order:, ..) -> set_status(data, order, Delivered)
    WasReturned(order:) -> set_status(data, order, Returned)
    PriceHeard(sku:, price:) ->
      Data(..data, prices: table.insert(data.prices, sku, price))
  }
}

fn set_status(data: Data, id: Id, status: Status) -> Data {
  case table.get(data.orders, id) {
    Ok(order) ->
      Data(
        ..data,
        orders: table.insert(data.orders, id, Order(..order, status:)),
      )
    Error(Nil) -> data
  }
}

fn is_open(status: Status) -> Bool {
  status == AwaitingStock || status == AwaitingPayment
}

// Inputs

pub type NewOrder {
  NewOrder(customer: String, email: String, address: String, lines: Bag(Line))
}

fn place_order() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Customer },
    requires: [
      customer_is_named(),
      email_is_given(),
      address_is_given(),
      at_least_one_line(),
      each_product_is_1_to_10(),
      prices_are_positive(),
    ],
    events: fn(data: Data, ask: Ask(Caller, NewOrder), step: Step) {
      let NewOrder(customer:, email:, address:, lines:) = ask.what
      use <- refuse(
        unless: bag.all(lines, satisfying: fn(line) {
          table.get(data.prices, line.sku) == Ok(line.unit_price)
        }),
        with: StalePrice,
      )
      Ok([
        Placed(
          order: tazuna.new_id(step, "order"),
          customer:,
          email:,
          address:,
          lines:,
          total: bag.sum(lines, of: line_total),
          pay_by: instant.add(step.now, time_to_pay()),
        ),
      ])
    },
    ensures: [the_order_waits_for_stock()],
  )
}

fn line_total(line: Line) -> Int {
  line.quantity * line.unit_price
}

fn time_to_pay() -> duration.Duration {
  duration.minutes(30)
}

fn customer_is_named() -> Rule(fn(NewOrder) -> Bool) {
  tazuna.rule(fn(new: NewOrder) { new.customer != "" })
}

fn email_is_given() -> Rule(fn(NewOrder) -> Bool) {
  tazuna.rule(fn(new: NewOrder) { string.length(new.email) >= 3 })
}

fn address_is_given() -> Rule(fn(NewOrder) -> Bool) {
  tazuna.rule(fn(new: NewOrder) { new.address != "" })
}

fn at_least_one_line() -> Rule(fn(NewOrder) -> Bool) {
  tazuna.rule(fn(new: NewOrder) { bag.size(new.lines) >= 1 })
}

fn each_product_is_1_to_10() -> Rule(fn(NewOrder) -> Bool) {
  tazuna.rule(fn(new: NewOrder) {
    bag.all(new.lines, satisfying: fn(line) {
      line.quantity >= 1 && line.quantity <= 10
    })
  })
}

fn prices_are_positive() -> Rule(fn(NewOrder) -> Bool) {
  tazuna.rule(fn(new: NewOrder) {
    bag.all(new.lines, satisfying: fn(line) { line.unit_price > 0 })
  })
}

fn the_order_waits_for_stock() -> Rule(
  fn(Change(Data), Ask(Caller, NewOrder), Step) -> Bool,
) {
  tazuna.rule(fn(data: Change(Data), _ask: Ask(Caller, NewOrder), step: Step) {
    case table.get(data.after.orders, tazuna.new_id(step, "order")) {
      Ok(order) -> order.status == AwaitingStock
      Error(Nil) -> False
    }
  })
}

fn cancel_order() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Customer || ask.who == Staff },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), _step) {
      use order <- table.lookup(data.orders, ask.what, or: UnknownOrder)
      use <- refuse(
        unless: is_open(order.status) || order.status == Paid,
        with: TooLate,
      )
      let reason = case ask.who {
        Staff -> "cancelled by staff"
        _ -> "cancelled by customer"
      }
      Ok([dropped(ask.what, order, reason)])
    },
    ensures: [the_order_is_cancelled()],
  )
}

fn dropped(id: Id, order: Order, reason: String) -> Event {
  Dropped(order: id, customer: order.customer, email: order.email, reason:)
}

fn the_order_is_cancelled() -> Rule(
  fn(Change(Data), Ask(Caller, Id), Step) -> Bool,
) {
  tazuna.rule(fn(data: Change(Data), ask: Ask(Caller, Id), _step) {
    case table.get(data.after.orders, ask.what) {
      Ok(order) -> order.status == Cancelled
      Error(Nil) -> False
    }
  })
}

/// Drops the order if it still waits for stock or payment.
fn drop_open(data: Data, id: Id, reason: String) -> List(Event) {
  case table.get(data.orders, id) {
    Ok(order) ->
      case is_open(order.status) {
        True -> [dropped(id, order, reason)]
        False -> []
      }
    Error(Nil) -> []
  }
}

/// News moves an order on only from the status that it is about, so what comes
/// late or twice leaves it alone.
fn from(
  data: Data,
  id: Id,
  status: Status,
  then: fn(Order) -> Event,
) -> List(Event) {
  case table.get(data.orders, id) {
    Ok(order) ->
      case order.status == status {
        True -> [then(order)]
        False -> []
      }
    Error(Nil) -> []
  }
}

fn hear_reservation() -> Input(Data, Event) {
  tazuna.on_message(
    from: inventory.reservations(),
    late_by: NoLimit,
    events: fn(data, news: Reservation, _step) {
      case news {
        Reserved(order:) ->
          from(data, order, AwaitingStock, fn(_) { StockWasReserved(order:) })
        Unavailable(order:, ..) -> drop_open(data, order, "out of stock")
      }
    },
  )
}

fn hear_payment() -> Input(Data, Event) {
  tazuna.on_message(
    from: payments.outcomes(),
    late_by: NoLimit,
    events: fn(data, news: PaymentOutcome, _step) {
      case news {
        ChargeCaptured(order:, ..) ->
          from(data, order, AwaitingPayment, fn(_) { WasPaid(order:) })
        ChargeDeclined(order:, reason:) ->
          drop_open(data, order, "payment declined: " <> reason)
        ChargeRefunded(..) -> []
      }
    },
  )
}

fn hear_delivery() -> Input(Data, Event) {
  tazuna.on_message(
    from: shipping.deliveries(),
    late_by: NoLimit,
    events: fn(data, news: Delivery, _step) {
      case news {
        ParcelDelivered(order:) ->
          from(data, order, Paid, fn(found) {
            WasDelivered(order:, customer: found.customer, email: found.email)
          })
        ParcelReturned(order:) ->
          from(data, order, Paid, fn(_) { WasReturned(order:) })
      }
    },
  )
}

fn hear_price() -> Input(Data, Event) {
  tazuna.on_message(
    from: catalog.price_changes(),
    late_by: NoLimit,
    events: fn(_data, news: PriceChanged, _step) {
      [PriceHeard(sku: news.sku, price: news.price)]
    },
  )
}

fn not_paid_in_time() -> Input(Data, Event) {
  tazuna.on_timer(
    rows: fn(data: Data) { data.orders },
    due: fn(order: Order) -> Option(Instant) {
      case is_open(order.status) {
        True -> Some(order.pay_by)
        False -> None
      }
    },
    late_by: AtMost(duration.milliseconds(0)),
    events: fn(_data, row: Row(Id, Order), _step) {
      [dropped(row.key, row.value, "not paid in time")]
    },
  )
}

fn order_status() -> Input(Data, Event) {
  tazuna.on_query(
    allows: fn(ask) { ask.who == Customer || ask.who == Staff },
    requires: [],
    result: fn(data: Data, ask: Ask(Caller, Id), _now) -> Option(Status) {
      case table.get(data.orders, ask.what) {
        Ok(order) -> Some(order.status)
        Error(Nil) -> None
      }
    },
  )
}

/// How many of a customer's orders still wait for stock or payment.
fn open_orders() -> Input(Data, Event) {
  tazuna.on_query(
    allows: fn(ask) { ask.who == Customer || ask.who == Staff },
    requires: [a_customer_is_named()],
    result: fn(data: Data, ask: Ask(Caller, String), _now) -> Int {
      table.count(data.orders, where: fn(_id, order) {
        order.customer == ask.what && is_open(order.status)
      })
    },
  )
}

fn a_customer_is_named() -> Rule(fn(String) -> Bool) {
  tazuna.rule(fn(customer: String) { customer != "" })
}

// Outputs

fn tell_placed() -> Output(Data, Event) {
  tazuna.send(
    to: orders.placed(),
    messages: fn(event) {
      bag.from_list(case event {
        Placed(order:, customer:, email:, address:, lines:, total:, ..) -> [
          OrderPlaced(order:, customer:, email:, address:, lines:, total:),
        ]
        _ -> []
      })
    },
    promises: [
      an_order_told_has_lines_of_1_to_10(),
      an_order_told_costs_money(),
      an_order_told_has_an_address(),
    ],
  )
}

fn an_order_told_has_lines_of_1_to_10() -> Rule(
  fn(OrderPlaced, Instant, Past) -> Bool,
) {
  tazuna.rule(fn(told: OrderPlaced, _sent_at, _past) {
    bag.size(told.lines) >= 1
    && bag.all(told.lines, satisfying: fn(line) {
      line.quantity >= 1 && line.quantity <= 10
    })
  })
}

fn an_order_told_costs_money() -> Rule(fn(OrderPlaced, Instant, Past) -> Bool) {
  tazuna.rule(fn(told: OrderPlaced, _sent_at, _past) { told.total > 0 })
}

fn an_order_told_has_an_address() -> Rule(
  fn(OrderPlaced, Instant, Past) -> Bool,
) {
  tazuna.rule(fn(told: OrderPlaced, _sent_at, _past) { told.address != "" })
}

fn tell_cancelled() -> Output(Data, Event) {
  tazuna.send(
    to: orders.cancelled(),
    messages: fn(event) {
      bag.from_list(case event {
        Dropped(order:, reason:, ..) -> [OrderCancelled(order:, reason:)]
        _ -> []
      })
    },
    promises: [a_reason_is_given()],
  )
}

fn a_reason_is_given() -> Rule(fn(OrderCancelled, Instant, Past) -> Bool) {
  tazuna.rule(fn(told: OrderCancelled, _sent_at, _past) { told.reason != "" })
}

fn mail_customer() -> Output(Data, Event) {
  tazuna.send(
    to: mailer.order_mails(),
    messages: fn(event) {
      bag.from_list(case event {
        Placed(customer:, email:, ..) -> [mail(email, customer, "received")]
        Dropped(customer:, email:, ..) -> [mail(email, customer, "cancelled")]
        WasDelivered(customer:, email:, ..) -> [
          mail(email, customer, "delivered"),
        ]
        _ -> []
      })
    },
    promises: [],
  )
}

fn mail(to: String, customer: String, subject: String) -> Mail {
  Mail(to:, subject:, body: "Hello " <> customer <> ", your order: " <> subject)
}

// Always

fn every_order_has_a_line() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.orders, satisfying: fn(_id, order) {
      bag.size(order.lines) >= 1
    })
  })
}

fn every_total_is_the_sum_of_its_lines() -> Rule(
  fn(Data, OwnPast(Event)) -> Bool,
) {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.orders, satisfying: fn(_id, order) {
      order.total == bag.sum(order.lines, of: line_total)
    })
  })
}

fn every_total_is_positive() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.orders, satisfying: fn(_id, order) { order.total > 0 })
  })
}

fn every_known_price_is_positive() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.prices, satisfying: fn(_sku, price) { price > 0 })
  })
}

fn each_order_placed_is_open_paid_or_cancelled() -> Rule(
  fn(Data, OwnPast(Event)) -> Bool,
) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    bag.all(own.events, satisfying: fn(event) {
      case event.message {
        Placed(order:, pay_by:, ..) ->
          pay_by == instant.add(event.at, time_to_pay())
          && {
            was_paid_or_dropped(own, order)
            || case table.get(data.orders, order) {
              Ok(found) -> is_open(found.status) && found.pay_by == pay_by
              Error(Nil) -> False
            }
          }
        _ -> True
      }
    })
  })
}

fn was_paid_or_dropped(own: OwnPast(Event), id: Id) -> Bool {
  bag.any(own.events, satisfying: fn(event) {
    case event.message {
      WasPaid(order:) | Dropped(order:, ..) -> order == id
      _ -> False
    }
  })
}

// Deadlines

fn a_placed_order_is_paid_or_cancelled_within_30_minutes() -> Deadline(
  OwnPast(Event),
) {
  tazuna.deadline(
    after: tazuna.own_events(),
    by: fn(event, at) {
      case event {
        Placed(..) -> Some(instant.add(at, time_to_pay()))
        _ -> None
      }
    },
    done: fn(event, own) {
      case event {
        Placed(order:, ..) -> was_paid_or_dropped(own, order)
        _ -> True
      }
    },
  )
}

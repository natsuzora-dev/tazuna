//// Orders: staff set prices, and customers place and cancel orders.

import gleam/option.{type Option, None, Some}
import shop_spec/caller.{type Caller, Customer, Staff}
import shop_spec/inventory_contract.{type StockMessage, StockHeld, StockShort}
import shop_spec/mail_provider.{type Mail}
import shop_spec/orders_contract.{type Line}
import shop_spec/payments_contract.{
  type PaymentMessage, PaymentFailed, PaymentTaken,
}
import tazuna.{
  type Ask, type Id, type Input, type Output, type OwnPast, type Past, type Row,
  type Rule, type Service, type Step, AtMost,
}
import tazuna/bag.{type Bag}
import tazuna/duration
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

pub type Data {
  Data(prices: Table(String, Int), orders: Table(Id, Order))
}

pub type Order {
  Order(total: Int, pay_by: Instant, status: Status)
}

pub type Status {
  AwaitingStock
  AwaitingPayment
  Confirmed
  Cancelled
}

pub type Event {
  PriceSet(sku: String, price: Int)
  OrderPlaced(order: Id, lines: Bag(Line), total: Int, pay_by: Instant)
  PaymentRequested(order: Id, amount: Int)
  OrderConfirmed(order: Id, paid: Int)
  OrderCancelled(order: Id)
}

pub type NewPrice {
  NewPrice(sku: String, price: Int)
}

pub type Refusal {
  NoSuchProduct
  NoSuchOrder
  NotOpen
}

pub fn service() -> Service {
  tazuna.service(
    "orders",
    start: Data(prices: table.new(), orders: table.new()),
    apply: apply,
    inputs: [
      set_price(),
      place_order(),
      cancel_order(),
      order_status(),
      hear_inventory(),
      hear_payments(),
      cancel_unpaid(),
    ],
    outputs: [tell_others(), send_mail()],
    always: [
      every_price_is_positive(),
      every_total_is_positive(),
      the_data_agree_with_what_was_sent(),
    ],
    deadlines: [
      orders_contract.every_order_is_confirmed_or_cancelled_in_16_minutes(),
    ],
    own_deadlines: [],
  )
}

fn apply(data: Data, event: Event) -> Data {
  case event {
    PriceSet(sku:, price:) ->
      Data(..data, prices: table.insert(data.prices, sku, price))
    OrderPlaced(order:, total:, pay_by:, ..) -> {
      let new = Order(total:, pay_by:, status: AwaitingStock)
      Data(..data, orders: table.insert(data.orders, order, new))
    }
    PaymentRequested(order:, ..) -> set_status(data, order, AwaitingPayment)
    OrderConfirmed(order:, ..) -> set_status(data, order, Confirmed)
    OrderCancelled(order:) -> set_status(data, order, Cancelled)
  }
}

fn set_status(data: Data, order: Id, status: Status) -> Data {
  case table.get(data.orders, order) {
    Ok(found) -> {
      let changed = Order(..found, status:)
      Data(..data, orders: table.insert(data.orders, order, changed))
    }
    Error(Nil) -> data
  }
}

fn set_price() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [sku_is_not_empty(), price_is_positive()],
    events: fn(_data, ask: Ask(Caller, NewPrice), _step) -> Result(
      List(Event),
      Nil,
    ) {
      Ok([PriceSet(sku: ask.what.sku, price: ask.what.price)])
    },
    ensures: [],
  )
}

fn sku_is_not_empty() -> Rule(fn(NewPrice) -> Bool) {
  tazuna.rule(fn(new: NewPrice) { new.sku != "" })
}

fn price_is_positive() -> Rule(fn(NewPrice) -> Bool) {
  tazuna.rule(fn(new: NewPrice) { new.price > 0 })
}

fn place_order() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Customer },
    requires: [order_has_lines(), every_quantity_is_1_to_10()],
    events: fn(data: Data, ask: Ask(Caller, Bag(Line)), step: Step) {
      let lines = ask.what
      let all_have_a_price =
        bag.all(lines, satisfying: fn(line) {
          table.get(data.prices, line.sku) != Error(Nil)
        })
      case all_have_a_price {
        True -> {
          let order = tazuna.new_id(step, "order")
          let total =
            bag.sum(lines, of: fn(line) {
              line.quantity * price_of(data, line.sku)
            })
          let pay_by = instant.add(step.now, duration.minutes(15))
          Ok([OrderPlaced(order:, lines:, total:, pay_by:)])
        }
        False -> Error(NoSuchProduct)
      }
    },
    ensures: [],
  )
}

fn order_has_lines() -> Rule(fn(Bag(Line)) -> Bool) {
  tazuna.rule(fn(lines) { bag.size(lines) > 0 })
}

fn every_quantity_is_1_to_10() -> Rule(fn(Bag(Line)) -> Bool) {
  tazuna.rule(fn(lines) {
    bag.all(lines, satisfying: fn(line: Line) {
      line.quantity >= 1 && line.quantity <= 10
    })
  })
}

fn price_of(data: Data, sku: String) -> Int {
  case table.get(data.prices, sku) {
    Ok(price) -> price
    Error(Nil) -> 0
  }
}

fn cancel_order() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Customer },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), _step) {
      use found <- table.lookup(data.orders, ask.what, or: NoSuchOrder)
      case is_open(found) {
        True -> Ok([OrderCancelled(order: ask.what)])
        False -> Error(NotOpen)
      }
    },
    ensures: [],
  )
}

fn order_status() -> Input(Data, Event) {
  tazuna.on_query(
    allows: fn(ask) { ask.who == Customer },
    requires: [],
    result: fn(data: Data, ask: Ask(Caller, Id), _now) -> Option(Status) {
      case table.get(data.orders, ask.what) {
        Ok(found) -> Some(found.status)
        Error(Nil) -> None
      }
    },
  )
}

fn hear_inventory() -> Input(Data, Event) {
  tazuna.on_message(
    from: inventory_contract.stock_messages(),
    late_by: AtMost(duration.minutes(1)),
    events: fn(data: Data, message: StockMessage, _step) {
      case table.get(data.orders, message.order), message {
        Ok(Order(status: AwaitingStock, total:, ..)), StockHeld(order:) -> [
          PaymentRequested(order:, amount: total),
        ]
        Ok(Order(status: AwaitingStock, ..)), StockShort(order:) -> [
          OrderCancelled(order:),
        ]
        _, _ -> []
      }
    },
  )
}

fn hear_payments() -> Input(Data, Event) {
  tazuna.on_message(
    from: payments_contract.payment_messages(),
    late_by: AtMost(duration.minutes(1)),
    events: fn(data: Data, message: PaymentMessage, _step) {
      case table.get(data.orders, message.order), message {
        Ok(Order(status: AwaitingPayment, total:, ..)), PaymentTaken(order:, ..)
        -> [OrderConfirmed(order:, paid: total)]
        Ok(Order(status: AwaitingPayment, ..)), PaymentFailed(order:) -> [
          OrderCancelled(order:),
        ]
        _, _ -> []
      }
    },
  )
}

fn cancel_unpaid() -> Input(Data, Event) {
  tazuna.on_timer(
    rows: fn(data: Data) { data.orders },
    due: fn(order: Order) {
      case is_open(order) {
        True -> Some(order.pay_by)
        False -> None
      }
    },
    late_by: AtMost(duration.minutes(1)),
    events: fn(_data, row: Row(Id, Order), _step) {
      [OrderCancelled(order: row.key)]
    },
  )
}

fn is_open(order: Order) -> Bool {
  case order.status {
    AwaitingStock | AwaitingPayment -> True
    Confirmed | Cancelled -> False
  }
}

fn tell_others() -> Output(Data, Event) {
  tazuna.send(
    to: orders_contract.order_messages(),
    messages: fn(event) {
      bag.from_list(case event {
        PriceSet(..) -> []
        OrderPlaced(order:, lines:, ..) -> [
          orders_contract.Placed(order:, lines:),
        ]
        PaymentRequested(order:, amount:) -> [
          orders_contract.PaymentDue(order:, amount:),
        ]
        OrderConfirmed(order:, ..) -> [orders_contract.Confirmed(order:)]
        OrderCancelled(order:) -> [orders_contract.Cancelled(order:)]
      })
    },
    promises: [
      orders_contract.every_quantity_is_positive(),
      orders_contract.no_payment_is_due_for_nothing(),
      orders_contract.no_order_is_both_confirmed_and_cancelled(),
    ],
  )
}

fn send_mail() -> Output(Data, Event) {
  tazuna.send(
    to: mail_provider.mails(),
    messages: fn(event) {
      bag.from_list(case event {
        OrderConfirmed(order:, paid:) -> [
          mail_provider.Confirmation(order:, paid:),
        ]
        OrderCancelled(order:) -> [mail_provider.Cancellation(order:)]
        PriceSet(..) | OrderPlaced(..) | PaymentRequested(..) -> []
      })
    },
    promises: [every_confirmed_order_is_paid_in_full()],
  )
}

fn every_confirmed_order_is_paid_in_full() -> Rule(
  fn(Mail, Instant, Past) -> Bool,
) {
  tazuna.rule(fn(mail: Mail, _sent_at, past) {
    case mail {
      mail_provider.Confirmation(order:, paid:) ->
        payments_contract.was_sent(past, PaymentTaken(order:, amount: paid))
      mail_provider.Cancellation(..) -> True
    }
  })
}

fn every_price_is_positive() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _past) {
    table.all(data.prices, satisfying: fn(_sku, price) { price > 0 })
  })
}

fn every_total_is_positive() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _past) {
    table.all(data.orders, satisfying: fn(_order, order) { order.total > 0 })
  })
}

/// Everything that orders promises rests on this: others see what was sent, and
/// orders goes by its data.
fn the_data_agree_with_what_was_sent() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, past: OwnPast(Event)) {
    bag.all(
      tazuna.history(past.shared, orders_contract.order_messages()),
      satisfying: fn(sent) {
        case sent.message, table.get(data.orders, sent.message.order) {
          orders_contract.Placed(order:, ..), Ok(found) ->
            orders_contract.is_confirmed_or_cancelled(past.shared, order)
            || is_open(found)
            && found.pay_by == instant.add(sent.at, duration.minutes(15))
          orders_contract.PaymentDue(amount:, ..), Ok(found) ->
            found.total == amount
          orders_contract.Confirmed(..), Ok(found) -> found.status == Confirmed
          orders_contract.Cancelled(..), Ok(found) -> found.status == Cancelled
          _, Error(Nil) -> False
        }
      },
    )
  })
}

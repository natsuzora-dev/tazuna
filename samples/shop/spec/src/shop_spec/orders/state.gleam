import gleam/option.{None, Some}
import shop_spec/events.{type Line, type PaymentEvent, type StockEvent}
import tazuna.{type ApplyContext, type Id}
import tazuna/bag.{type Bag}
import tazuna/duration
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

pub type Status {
  AwaitingStock
  AwaitingPayment
  Confirmed
  Cancelled(reason: Reason)
}

pub type Reason {
  ByCustomer
  OutOfStock
  PaymentFailed
  NotPaidInTime
}

/// An order: where to mail the customer, what they bought, the total in
/// cents at the prices when they ordered, and when it must be paid by.
pub type Order {
  Order(
    email: String,
    lines: Bag(Line),
    total: Int,
    status: Status,
    pay_by: Instant,
  )
}

/// Orders by id, and the price of each product in cents by SKU.
pub type Records {
  Records(orders: Table(Id, Order), prices: Table(String, Int))
}

pub type Event {
  PriceSet(sku: String, price: Int)
  OrderPlaced(order: Id, email: String, lines: Bag(Line), total: Int)
  PaymentDue(order: Id, amount: Int)
  OrderConfirmed(order: Id)
  OrderCancelled(order: Id, reason: Reason)
  StockNews(news: StockEvent)
  PaymentNews(news: PaymentEvent)
}

pub fn apply(ctx: ApplyContext(Records), event: Event) -> Records {
  let records = ctx.records
  case event {
    PriceSet(sku, price) ->
      Records(..records, prices: table.insert(records.prices, sku, price))
    OrderPlaced(order, email, lines, total) ->
      Records(
        ..records,
        orders: table.insert(
          records.orders,
          order,
          Order(
            email: email,
            lines: lines,
            total: total,
            status: AwaitingStock,
            pay_by: instant.add(ctx.now, time_to_pay()),
          ),
        ),
      )
    PaymentDue(order, _amount) -> set_status(records, order, AwaitingPayment)
    OrderConfirmed(order) -> set_status(records, order, Confirmed)
    OrderCancelled(order, reason) ->
      set_status(records, order, Cancelled(reason))
    StockNews(_) | PaymentNews(_) -> records
  }
}

/// How long a customer has to pay.
pub fn time_to_pay() -> duration.Duration {
  duration.minutes(15)
}

fn set_status(records: Records, id: Id, status: Status) -> Records {
  case table.get(records.orders, id) {
    Some(order) ->
      Records(
        ..records,
        orders: table.insert(records.orders, id, Order(..order, status: status)),
      )
    None -> records
  }
}

pub fn is_open(status: Status) -> Bool {
  case status {
    AwaitingStock | AwaitingPayment -> True
    Confirmed | Cancelled(_) -> False
  }
}

pub fn invariants(records: Records) -> tazuna.Rules {
  [
    #(
      "every price is positive",
      table.all(records.prices, satisfying: fn(_sku, price) { price > 0 }),
    ),
    #(
      "every total is positive",
      table.all(records.orders, satisfying: fn(_id, order) { order.total > 0 }),
    ),
  ]
}

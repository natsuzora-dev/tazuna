//// Orders' records, the events that write them, the rules they keep, and
//// the source `order` that orders publishes.

import shop_spec/inventory/stock_events.{type StockEvent}
import shop_spec/orders/order_events.{type Line, type OrderEvent}
import shop_spec/payments/payment_events.{type PaymentEvent}
import tazuna.{type ApplyContext, type Id, type Source}
import tazuna/bag.{type Bag}
import tazuna/duration.{type Duration}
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
  ByShop(reason: ShopReason)
}

pub type ShopReason {
  NoStock
  PaymentDeclined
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
  PaymentRequested(order: Id, amount: Int)
  OrderConfirmed(order: Id)
  OrderCancelled(order: Id, reason: Reason)
  StockNews(news: StockEvent)
  PaymentNews(news: PaymentEvent)
}

pub fn apply(ctx: ApplyContext(Records), event: Event) -> Records {
  let records = ctx.records
  case event {
    PriceSet(sku:, price:) ->
      Records(..records, prices: table.insert(records.prices, sku, price))
    OrderPlaced(order:, email:, lines:, total:) ->
      Records(
        ..records,
        orders: table.insert(
          records.orders,
          order,
          Order(
            email:,
            lines:,
            total:,
            status: AwaitingStock,
            pay_by: instant.add(ctx.now, time_to_pay()),
          ),
        ),
      )
    PaymentRequested(order:, ..) -> set_status(records, order, AwaitingPayment)
    OrderConfirmed(order:) -> set_status(records, order, Confirmed)
    OrderCancelled(order:, reason:) ->
      set_status(records, order, Cancelled(reason:))
    StockNews(..) | PaymentNews(..) -> records
  }
}

pub fn time_to_pay() -> Duration {
  duration.minutes(15)
}

fn set_status(records: Records, order: Id, status: Status) -> Records {
  case table.get(records.orders, order) {
    Ok(found) ->
      Records(
        ..records,
        orders: table.insert(records.orders, order, Order(..found, status:)),
      )
    Error(Nil) -> records
  }
}

pub fn is_open(status: Status) -> Bool {
  case status {
    AwaitingStock | AwaitingPayment -> True
    Confirmed | Cancelled(..) -> False
  }
}

pub fn invariants() -> List(tazuna.Rule(Records)) {
  [
    tazuna.rule("every price is positive", fn(records: Records) {
      table.all(records.prices, satisfying: fn(_sku, price) { price > 0 })
    }),
    tazuna.rule("every total is positive", fn(records: Records) {
      table.all(records.orders, satisfying: fn(_order, found) {
        found.total > 0
      })
    }),
  ]
}

/// The source `order`. Its type names the records as its owner, so only
/// orders declares it.
pub fn order_events() -> Source(Records, OrderEvent) {
  tazuna.source(name: "order")
}

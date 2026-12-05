//// Orders' records, the events that write them, and the rules they keep.

import shop_spec/inventory/events.{type StockEvent} as _inventory_events
import shop_spec/orders/events.{type Line} as _orders_events
import shop_spec/payments/events.{type PaymentEvent} as _payments_events
import tazuna.{type ApplyContext, type Id, type Rules}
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

/// Why an order was cancelled: by the customer, or by the shop.
pub type Reason {
  ByCustomer
  ByShop(reason: ShopReason)
}

/// Why the shop cancels an order.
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

/// How long a customer has to pay.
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

pub fn invariants(records: Records) -> Rules {
  [
    #(
      "every price is positive",
      table.all(records.prices, satisfying: fn(_sku, price) { price > 0 }),
    ),
    #(
      "every total is positive",
      table.all(records.orders, satisfying: fn(_order, found) {
        found.total > 0
      }),
    ),
  ]
}

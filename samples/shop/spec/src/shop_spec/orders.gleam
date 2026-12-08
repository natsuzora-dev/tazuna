//// Orders: staff set prices, and customers place and cancel orders.
////
//// This module holds what other services see of orders: its records, whose
//// type names orders as the owner of its source, and the source `order` with
//// the events it carries. `orders/service.gleam` defines the service.

import tazuna.{type Id, type Source}
import tazuna/bag.{type Bag}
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

pub type Line {
  Line(sku: String, quantity: Int)
}

pub fn order_events() -> Source(Records, OrderEvent) {
  tazuna.source(name: "order")
}

pub type OrderEvent {
  /// Hold these lines for the order.
  OrderPlaced(order: Id, lines: Bag(Line))
  /// The stock is held; charge the customer this many cents.
  PaymentRequested(order: Id, amount: Int)
  /// The order is paid, so its held stock is sold.
  OrderConfirmed(order: Id)
  /// The order will not go ahead: release its stock and return its money.
  OrderCancelled(order: Id)
}

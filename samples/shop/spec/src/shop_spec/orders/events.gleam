//// The events orders publishes on its source `order`.
////
//// In the running shop, orders asks inventory to hold stock by publishing
//// `OrderPlaced`, asks payments to charge the customer by publishing
//// `PaymentRequested`, and learns the outcome of each from their sources.
//// tazuna checks each service alone: a subscriber takes any event of the
//// source's type, and nothing in orders' spec ties its own events to these.
//// Orders' own `OrderPlaced` also keeps the email and the total, which the
//// one it publishes leaves out.

import tazuna.{type Id, type Source}
import tazuna/bag.{type Bag}

/// So many units of one product, named by its SKU.
pub type Line {
  Line(sku: String, quantity: Int)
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

pub fn order_events() -> Source(OrderEvent) {
  tazuna.source(name: "order")
}

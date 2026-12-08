//// The events orders publishes on its source `order`, which
//// `orders/state.order_events()` names.

import tazuna.{type Id}
import tazuna/bag.{type Bag}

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

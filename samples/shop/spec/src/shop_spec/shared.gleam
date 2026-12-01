//// What the shop's services share: who calls them, an order line, and the
//// events each service's source carries for the others.
////
//// Orders owns the source `order`. In the running shop it asks inventory to
//// hold stock by publishing `OrderPlaced` there, asks payments to charge the
//// customer by publishing `PaymentDue`, and learns the outcome of each from
//// their sources. tazuna checks each service alone: a subscriber takes any
//// event of the source's type, and nothing in orders' spec ties its own
//// events, such as `Placed`, to the events of `order`.

import tazuna.{type Id}
import tazuna/bag.{type Bag}

/// Who sends a request from outside: a shopper, or a member of staff.
pub type Caller {
  Customer
  Staff
}

/// So many units of one product, named by its SKU.
pub type Line {
  Line(sku: String, quantity: Int)
}

/// What orders publishes about an order.
pub type OrderEvent {
  /// Hold these lines for the order.
  OrderPlaced(order: Id, lines: Bag(Line))
  /// The stock is held; charge the customer this many cents.
  PaymentDue(order: Id, amount: Int)
  /// The order is paid, so its held stock is sold.
  OrderConfirmed(order: Id)
  /// The order will not go ahead: release its stock and return its money.
  OrderCancelled(order: Id)
}

/// What inventory publishes after it tries to hold an order's lines.
pub type StockEvent {
  StockHeld(order: Id)
  OutOfStock(order: Id)
}

/// What payments publishes about the charge for an order.
pub type PaymentEvent {
  PaymentCaptured(order: Id)
  PaymentFailed(order: Id)
}

pub fn order_events() -> tazuna.Source(OrderEvent) {
  tazuna.source(name: "order")
}

pub fn stock_events() -> tazuna.Source(StockEvent) {
  tazuna.source(name: "stock")
}

pub fn payment_events() -> tazuna.Source(PaymentEvent) {
  tazuna.source(name: "payment")
}

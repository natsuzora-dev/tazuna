//// What orders tells the others.

import shop/shared.{type Address, type Line, type ShippingMethod}
import tazuna.{type Id, type Topic}
import tazuna/bag.{type Bag}

pub type OrderEvent {
  /// Hold these lines for the order.
  OrderOpened(order: Id, lines: Bag(Line))
  /// The stock is held; charge the customer this many cents.
  PaymentDue(order: Id, amount: Int)
  /// The order is paid, so its held stock is sold.
  OrderPaid(order: Id)
  /// The order will not go ahead: release its stock and return its money.
  OrderWithdrawn(order: Id)
  /// Ship these lines to this address.
  ShipmentDue(
    order: Id,
    address: Address,
    method: ShippingMethod,
    lines: Bag(Line),
  )
}

pub type AfterSaleEvent {
  /// Send the customer a label to return the order from this address.
  ReturnApproved(order: Id, from: Address)
  /// Refund the customer this many cents of the order.
  RefundDue(order: Id, amount: Int)
}

pub fn order_events() -> Topic(OrderEvent) {
  tazuna.topic()
}

pub fn after_sale_events() -> Topic(AfterSaleEvent) {
  tazuna.topic()
}

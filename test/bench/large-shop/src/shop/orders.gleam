import shop/shared.{type Address, type Line, type ShippingMethod}
import tazuna.{type Id, type Topic}
import tazuna/bag.{type Bag}

pub type OrderEvent {
  OrderOpened(order: Id, lines: Bag(Line))
  PaymentDue(order: Id, amount: Int)
  OrderPaid(order: Id)
  OrderWithdrawn(order: Id)
  ShipmentDue(
    order: Id,
    address: Address,
    method: ShippingMethod,
    lines: Bag(Line),
  )
}

pub type AfterSaleEvent {
  ReturnApproved(order: Id, from: Address)
  RefundDue(order: Id, amount: Int)
}

pub fn order_events() -> Topic(OrderEvent) {
  tazuna.topic()
}

pub fn after_sale_events() -> Topic(AfterSaleEvent) {
  tazuna.topic()
}

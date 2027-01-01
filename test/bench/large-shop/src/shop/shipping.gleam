import shop/shared.{type Line, type ShippingMethod}
import tazuna.{type Id, type Topic}
import tazuna/bag.{type Bag}

pub type ShipmentEvent {
  ShipmentDispatched(order: Id, tracking: String)
  ShipmentDelivered(order: Id)
  ShipmentLost(order: Id)
}

pub type ReturnParcelEvent {
  ReturnReceived(order: Id, lines: Bag(Line))
}

pub type RateEvent {
  RateSet(method: ShippingMethod, fee: Int)
}

pub fn shipment_events() -> Topic(ShipmentEvent) {
  tazuna.topic()
}

pub fn return_parcel_events() -> Topic(ReturnParcelEvent) {
  tazuna.topic()
}

pub fn rate_events() -> Topic(RateEvent) {
  tazuna.topic()
}

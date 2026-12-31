//// What shipping tells the others.

import shop/shared.{type Line, type ShippingMethod}
import tazuna.{type Id, type Topic}
import tazuna/bag.{type Bag}

pub type ShipmentEvent {
  ShipmentDispatched(order: Id, tracking: String)
  ShipmentDelivered(order: Id)
  ShipmentLost(order: Id)
}

pub type ReturnParcelEvent {
  /// The warehouse has the returned lines back.
  ReturnReceived(order: Id, lines: Bag(Line))
}

pub type RateEvent {
  /// A shipment by `method` now costs the customer `fee` cents.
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

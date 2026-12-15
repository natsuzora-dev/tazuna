//// Shipping: buys a label for each paid order, tracks the parcel to the
//// customer, and brings returns back to the warehouse.
////
//// This module holds what other services see of shipping: its data, and
//// the topics `shipment_events`, `return_parcel_events` and `rate_events`
//// with the events they carry. `shipping/service.gleam` defines the service.

import gleam/option
import shop/orders
import tazuna
import tazuna/bag
import tazuna/instant
import tazuna/table

pub type ShipmentStatus {
  /// Waiting for the carrier to sell a label.
  Labelling
  /// The carrier refused a label; staff retry once the address is fixed.
  LabelRefused
  Labelled
  Packed
  Dispatched
  Delivered
  Lost
  Cancelled
}

/// A parcel to the customer of one order. `lost_by` is when a dispatched
/// parcel with no delivery scan counts as lost.
pub type Shipment {
  Shipment(
    address: orders.Address,
    method: orders.ShippingMethod,
    lines: bag.Bag(orders.Line),
    status: ShipmentStatus,
    tracking: option.Option(String),
    label_attempts: Int,
    packed_by: String,
    dispatched_at: instant.Instant,
    lost_by: instant.Instant,
    reshipped: Bool,
  )
}

pub type ReturnParcelStatus {
  AwaitingReturnLabel
  ReturnLabelSent
  ReturnArrived
}

/// A parcel the customer sends back for one order.
pub type ReturnParcel {
  ReturnParcel(
    from: orders.Address,
    lines: bag.Bag(orders.Line),
    status: ReturnParcelStatus,
    tracking: option.Option(String),
  )
}

pub type Data {
  Data(
    shipments: table.Table(tazuna.Id, Shipment),
    returns: table.Table(tazuna.Id, ReturnParcel),
    rates: table.Table(orders.ShippingMethod, Int),
  )
}

pub fn shipment_events() -> tazuna.Topic(ShipmentEvent) {
  tazuna.topic()
}

pub type ShipmentEvent {
  ShipmentDispatched(order: tazuna.Id, tracking: String)
  ShipmentDelivered(order: tazuna.Id)
  ShipmentLost(order: tazuna.Id)
}

pub fn return_parcel_events() -> tazuna.Topic(ReturnParcelEvent) {
  tazuna.topic()
}

pub type ReturnParcelEvent {
  /// The warehouse has the returned lines back.
  ReturnReceived(order: tazuna.Id, lines: bag.Bag(orders.Line))
}

pub fn rate_events() -> tazuna.Topic(RateEvent) {
  tazuna.topic()
}

pub type RateEvent {
  /// A shipment by `method` now costs the customer `fee` cents.
  RateSet(method: orders.ShippingMethod, fee: Int)
}

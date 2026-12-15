//// The carrier, an external that sells shipping labels and reports what
//// happens to each parcel.

import shop/orders
import tazuna
import tazuna/bag

/// A label for a parcel to the customer. The carrier echoes `order` as the
/// shipper's reference on every tracking event.
pub type LabelRequest {
  LabelRequest(
    order: tazuna.Id,
    address: orders.Address,
    method: orders.ShippingMethod,
    lines: bag.Bag(orders.Line),
  )
}

/// A label for a parcel the customer sends back.
pub type ReturnLabelRequest {
  ReturnLabelRequest(order: tazuna.Id, from: orders.Address)
}

pub type Label {
  Label(tracking: String)
}

pub type LabelRefusal {
  AddressUnknown
  ServiceUnavailable
}

pub fn tracking_events() -> tazuna.Topic(TrackingEvent) {
  tazuna.topic()
}

pub type TrackingEvent {
  ParcelDelivered(order: tazuna.Id, tracking: String)
  ParcelLost(order: tazuna.Id, tracking: String)
  ReturnParcelArrived(order: tazuna.Id, tracking: String)
}

pub fn external() -> tazuna.External {
  tazuna.external(name: "carrier", declarations: [
    tazuna.declare_external_command(create_label()),
    tazuna.declare_external_command(create_return_label()),
    tazuna.declare_topic(tracking_events()),
  ])
}

pub fn create_label() -> tazuna.ExternalCommand(
  LabelRequest,
  Label,
  LabelRefusal,
) {
  tazuna.external_command()
}

pub fn create_return_label() -> tazuna.ExternalCommand(
  ReturnLabelRequest,
  Label,
  LabelRefusal,
) {
  tazuna.external_command()
}

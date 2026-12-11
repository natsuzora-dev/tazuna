//// What other services see of shipping: its data, and the source
//// `delivery` with the events it carries. `shipping/service.gleam` defines
//// the service.

import gleam/option
import tazuna
import tazuna/instant
import tazuna/table

pub type ShipState {
  Pending
  Booking
  Stuck
  Booked
  OutForDelivery
  Delivered
  Returned
  Cancelled
}

pub type Shipment {
  Shipment(
    email: String,
    address: String,
    items: Int,
    state: ShipState,
    tracking: option.Option(String),
    late_at: instant.Instant,
    reported_late: Bool,
  )
}

pub type Data {
  Data(shipments: table.Table(tazuna.Id, Shipment))
}

pub fn delivery_events() -> tazuna.Topic(Delivery) {
  tazuna.topic()
}

/// How a parcel's journey ended.
pub type Delivery {
  ParcelDelivered(order: tazuna.Id)
  ParcelReturned(order: tazuna.Id)
}

//// What other services see of shipping: its records, whose type names
//// shipping as the owner of its source, and the source `delivery` with the
//// events it carries. `shipping/service.gleam` defines the service.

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

pub type Records {
  Records(shipments: table.Table(tazuna.Id, Shipment))
}

pub fn delivery_events() -> tazuna.Source(Records, Delivery) {
  tazuna.source(name: "delivery")
}

/// How a parcel's journey ended.
pub type Delivery {
  ParcelDelivered(order: tazuna.Id)
  ParcelReturned(order: tazuna.Id)
}

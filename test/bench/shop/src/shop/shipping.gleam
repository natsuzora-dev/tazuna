//// What other services see of shipping: its records, whose type names
//// shipping as the owner of its source, and the source `delivery` with the
//// events it carries. `shipping/service.gleam` defines the service.

import gleam/option.{type Option}
import tazuna.{type Id, type Source}
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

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
    tracking: Option(String),
    late_at: Instant,
    reported_late: Bool,
  )
}

pub type Records {
  Records(shipments: Table(Id, Shipment))
}

pub fn delivery_events() -> Source(Records, Delivery) {
  tazuna.source(name: "delivery")
}

/// How a parcel's journey ended.
pub type Delivery {
  ParcelDelivered(order: Id)
  ParcelReturned(order: Id)
}

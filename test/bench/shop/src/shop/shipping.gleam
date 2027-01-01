//// What shipping tells the others.

import tazuna.{type Id, type Topic}

/// How a parcel's journey ended.
pub type Delivery {
  ParcelDelivered(order: Id)
  ParcelReturned(order: Id)
}

pub fn deliveries() -> Topic(Delivery) {
  tazuna.topic()
}

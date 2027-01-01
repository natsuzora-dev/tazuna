//// What inventory tells the others.

import tazuna.{type Id, type Topic}
import tazuna/bag.{type Bag}

/// All of an order's lines are reserved, or none, and these SKUs are short.
pub type Reservation {
  Reserved(order: Id)
  Unavailable(order: Id, missing: Bag(String))
}

pub fn reservations() -> Topic(Reservation) {
  tazuna.topic()
}

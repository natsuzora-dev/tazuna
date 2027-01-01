import tazuna.{type Id, type Topic}
import tazuna/bag.{type Bag}

pub type Reservation {
  Reserved(order: Id)
  Unavailable(order: Id, missing: Bag(String))
}

pub fn reservations() -> Topic(Reservation) {
  tazuna.topic()
}

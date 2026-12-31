//// What the devices and leases tell.

import tazuna.{type Id, type Topic}

/// `number` goes up with each renewal of a lease.
pub type Renewal {
  Renewal(lease: Id, number: Int)
}

pub fn renewals() -> Topic(Renewal) {
  tazuna.topic()
}

pub type Ending {
  LeaseEnded(lease: Id)
}

pub fn endings() -> Topic(Ending) {
  tazuna.topic()
}

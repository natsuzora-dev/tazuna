//// What other services see of inventory: its records, whose type names
//// inventory as the owner of its source, and the source `reservation` with
//// the events it carries. `inventory/service.gleam` defines the service.

import shop/shared.{type Line}
import tazuna.{type Id, type Source}
import tazuna/bag.{type Bag}
import tazuna/table.{type Table}

/// Units on hand per SKU, and the lines each order holds.
pub type Records {
  Records(stock: Table(String, Int), reservations: Table(Id, Bag(Line)))
}

pub fn reservation_events() -> Source(Records, Reservation) {
  tazuna.source(name: "reservation")
}

/// The outcome of reserving an order's lines: all of them, or none and the
/// SKUs short of stock.
pub type Reservation {
  Reserved(order: Id)
  Unavailable(order: Id, missing: Bag(String))
}

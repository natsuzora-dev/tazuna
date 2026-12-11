//// What other services see of inventory: its records, whose type names
//// inventory as the owner of its source, and the source `reservation` with
//// the events it carries. `inventory/service.gleam` defines the service.

import shop/shared
import tazuna
import tazuna/bag
import tazuna/table

/// Units on hand per SKU, and the lines each order holds.
pub type Records {
  Records(
    stock: table.Table(String, Int),
    reservations: table.Table(tazuna.Id, bag.Bag(shared.Line)),
  )
}

pub fn reservation_events() -> tazuna.Source(Records, Reservation) {
  tazuna.source(name: "reservation")
}

/// The outcome of reserving an order's lines: all of them, or none and the
/// SKUs short of stock.
pub type Reservation {
  Reserved(order: tazuna.Id)
  Unavailable(order: tazuna.Id, missing: bag.Bag(String))
}

//// Inventory: staff restock products, and inventory holds stock for orders.
////
//// This module holds what other services see of inventory: its records, whose
//// type names inventory as the owner of its source, and the source `stock`
//// with the events it carries. `inventory/service.gleam` defines the service.

import shop_spec/orders.{type Line}
import tazuna.{type Id, type Source}
import tazuna/bag.{type Bag}
import tazuna/table.{type Table}

/// Units on the shelf by SKU, and the lines held for each open order.
pub type Records {
  Records(stock: Table(String, Int), holds: Table(Id, Bag(Line)))
}

pub fn stock_events() -> Source(Records, StockEvent) {
  tazuna.source(name: "stock")
}

pub type StockEvent {
  StockHeld(order: Id)
  StockHoldFailed(order: Id)
}

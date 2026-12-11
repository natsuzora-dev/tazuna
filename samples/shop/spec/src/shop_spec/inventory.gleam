//// Inventory: staff restock products, and inventory holds stock for orders.
////
//// This module holds what other services see of inventory: its records, whose
//// type names inventory as the owner of its source, and the source `stock`
//// with the events it carries. `inventory/service.gleam` defines the service.

import shop_spec/orders
import tazuna
import tazuna/bag
import tazuna/table

/// Units on the shelf by SKU, and the lines held for each open order.
pub type Records {
  Records(
    stock: table.Table(String, Int),
    holds: table.Table(tazuna.Id, bag.Bag(orders.Line)),
  )
}

pub fn stock_events() -> tazuna.Source(Records, StockEvent) {
  tazuna.source(name: "stock")
}

pub type StockEvent {
  StockReserved(order: tazuna.Id)
  StockShort(order: tazuna.Id)
}

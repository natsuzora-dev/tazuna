//// Inventory: staff and the warehouse keep the stock of each product, and
//// inventory holds stock for orders and reorders from suppliers.
////
//// This module holds what other services see of inventory: its data, and
//// the topics `stock_events` and `availability_events` with the events
//// they carry. `inventory/service.gleam` defines the service.

import shop/orders
import tazuna
import tazuna/bag
import tazuna/instant
import tazuna/table

/// The stock of one SKU: the units on the shelf that no order holds, when
/// and how much to reorder, the units written off and sold so far, whether
/// the product is discontinued, where it sits, and when staff last counted.
pub type StockItem {
  StockItem(
    on_hand: Int,
    reorder_point: Int,
    reorder_units: Int,
    damaged: Int,
    sold: Int,
    discontinued: Bool,
    bin: String,
    counted_at: instant.Instant,
  )
}

pub type ReorderStatus {
  Ordered
  Received
  Cancelled
}

/// Units of a SKU ordered from a supplier, due by `expected_by`.
pub type Reorder {
  Reorder(
    sku: String,
    units: Int,
    supplier: String,
    status: ReorderStatus,
    expected_by: instant.Instant,
    received_units: Int,
  )
}

pub type Data {
  Data(
    stock: table.Table(String, StockItem),
    holds: table.Table(tazuna.Id, bag.Bag(orders.Line)),
    reorders: table.Table(tazuna.Id, Reorder),
  )
}

pub fn stock_events() -> tazuna.Topic(StockEvent) {
  tazuna.topic()
}

pub type StockEvent {
  StockReserved(order: tazuna.Id)
  StockShort(order: tazuna.Id)
}

pub fn availability_events() -> tazuna.Topic(AvailabilityEvent) {
  tazuna.topic()
}

pub type AvailabilityEvent {
  OutOfStock(sku: String)
  BackInStock(sku: String)
}

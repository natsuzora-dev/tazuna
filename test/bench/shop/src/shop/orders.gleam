//// What other services see of orders: its records, whose type names orders
//// as the owner of its sources, and the sources `order placed` and
//// `order cancelled` with the events they carry. `orders/service.gleam`
//// defines the service.

import shop/shared
import tazuna
import tazuna/bag
import tazuna/instant
import tazuna/table

pub type Status {
  AwaitingStock
  AwaitingPayment
  Paid
  Delivered
  Returned
  Cancelled
}

pub type Order {
  Order(
    customer: String,
    email: String,
    address: String,
    lines: bag.Bag(shared.Line),
    total: Int,
    status: Status,
    pay_by: instant.Instant,
  )
}

/// Orders by id, and the catalog's current price per SKU in cents.
pub type Records {
  Records(
    orders: table.Table(tazuna.Id, Order),
    prices: table.Table(String, Int),
  )
}

pub fn order_placed_events() -> tazuna.Source(Records, OrderPlaced) {
  tazuna.source(name: "order placed")
}

pub fn order_cancelled_events() -> tazuna.Source(Records, OrderCancelled) {
  tazuna.source(name: "order cancelled")
}

/// An order was placed.
pub type OrderPlaced {
  OrderPlaced(
    order: tazuna.Id,
    customer: String,
    email: String,
    address: String,
    lines: bag.Bag(shared.Line),
    total: Int,
  )
}

/// An order was cancelled, by the customer or because it was never paid or
/// never reserved.
pub type OrderCancelled {
  OrderCancelled(order: tazuna.Id, reason: String)
}

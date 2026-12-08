//// What other services see of orders: its records, whose type names orders
//// as the owner of its sources, and the sources `order placed` and
//// `order cancelled` with the events they carry. `orders/service.gleam`
//// defines the service.

import shop/shared.{type Line}
import tazuna.{type Id, type Source}
import tazuna/bag.{type Bag}
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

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
    lines: Bag(Line),
    total: Int,
    status: Status,
    pay_by: Instant,
  )
}

/// Orders by id, and the catalog's current price per SKU in cents.
pub type Records {
  Records(orders: Table(Id, Order), prices: Table(String, Int))
}

pub fn order_placed_events() -> Source(Records, OrderPlaced) {
  tazuna.source(name: "order placed")
}

pub fn order_cancelled_events() -> Source(Records, OrderCancelled) {
  tazuna.source(name: "order cancelled")
}

/// An order was placed.
pub type OrderPlaced {
  OrderPlaced(
    order: Id,
    customer: String,
    email: String,
    address: String,
    lines: Bag(Line),
    total: Int,
  )
}

/// An order was cancelled, by the customer or because it was never paid or
/// never reserved.
pub type OrderCancelled {
  OrderCancelled(order: Id, reason: String)
}

//// What orders tells the others.

import shop/shared.{type Line}
import tazuna.{type Id, type Topic}
import tazuna/bag.{type Bag}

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

/// By the customer, or because it was never paid or never reserved.
pub type OrderCancelled {
  OrderCancelled(order: Id, reason: String)
}

pub fn placed() -> Topic(OrderPlaced) {
  tazuna.topic()
}

pub fn cancelled() -> Topic(OrderCancelled) {
  tazuna.topic()
}

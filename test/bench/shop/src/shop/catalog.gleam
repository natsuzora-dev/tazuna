//// What the catalog tells the others.

import tazuna.{type Topic}

/// A product's new price.
pub type PriceChanged {
  PriceChanged(sku: String, price: Int)
}

pub fn price_changes() -> Topic(PriceChanged) {
  tazuna.topic()
}

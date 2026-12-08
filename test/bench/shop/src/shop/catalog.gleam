//// What other services see of the catalog: its records, whose type names
//// the catalog as the owner of its source, and the source `price changed`
//// with the events it carries. `catalog/service.gleam` defines the service.

import tazuna.{type Source}
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

pub type Product {
  Product(name: String, price: Int, active: Bool)
}

/// A sale: the percentage off, and when it ends.
pub type Sale {
  Sale(percent: Int, ends: Instant)
}

/// Products by SKU, and the sales by SKU.
pub type Records {
  Records(products: Table(String, Product), sales: Table(String, Sale))
}

pub fn price_changed_events() -> Source(Records, PriceChanged) {
  tazuna.source(name: "price changed")
}

/// A product's new price.
pub type PriceChanged {
  PriceChanged(sku: String, price: Int)
}

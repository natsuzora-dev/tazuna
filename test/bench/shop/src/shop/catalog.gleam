//// What other services see of the catalog: its records, whose type names
//// the catalog as the owner of its source, and the source `price changed`
//// with the events it carries. `catalog/service.gleam` defines the service.

import tazuna
import tazuna/instant
import tazuna/table

pub type Product {
  Product(name: String, price: Int, active: Bool)
}

/// A sale: the percentage off, and when it ends.
pub type Sale {
  Sale(percent: Int, ends: instant.Instant)
}

/// Products by SKU, and the sales by SKU.
pub type Records {
  Records(
    products: table.Table(String, Product),
    sales: table.Table(String, Sale),
  )
}

pub fn price_changed_events() -> tazuna.Source(Records, PriceChanged) {
  tazuna.source(name: "price changed")
}

/// A product's new price.
pub type PriceChanged {
  PriceChanged(sku: String, price: Int)
}

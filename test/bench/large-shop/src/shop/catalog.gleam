//// Catalog: staff describe, price and list the products the shop sells.
////
//// This module holds what other services see of the catalog: its data, and
//// the topics `price_events` and `product_events` with the events they
//// carry. `catalog/service.gleam` defines the service.

import tazuna
import tazuna/instant
import tazuna/table

pub type TaxClass {
  StandardRate
  ReducedRate
  Exempt
}

pub type Visibility {
  Unlisted
  Listed
  Archived
}

/// A product by SKU: its text, its price in cents and the price it is
/// compared with on a sale (0 for none), how it is taxed and shipped, and
/// whether customers see it.
pub type Product {
  Product(
    name: String,
    description: String,
    category: String,
    price: Int,
    compare_at: Int,
    tax_class: TaxClass,
    weight_grams: Int,
    visibility: Visibility,
    sold_out: Bool,
    created_at: instant.Instant,
  )
}

pub type Category {
  Category(title: String, visible: Bool)
}

pub type Data {
  Data(
    products: table.Table(String, Product),
    categories: table.Table(String, Category),
  )
}

pub fn price_events() -> tazuna.Topic(PriceEvent) {
  tazuna.topic()
}

pub type PriceEvent {
  PriceChanged(sku: String, price: Int)
}

pub fn product_events() -> tazuna.Topic(ProductEvent) {
  tazuna.topic()
}

pub type ProductEvent {
  /// Customers can buy the product at this price.
  ProductListed(sku: String, price: Int)
  /// Customers can no longer buy the product.
  ProductDelisted(sku: String)
  /// The shop will never sell the product again.
  ProductArchived(sku: String)
}

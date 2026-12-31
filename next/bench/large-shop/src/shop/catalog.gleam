//// What the catalog tells the others.

import tazuna.{type Topic}

pub type PriceEvent {
  PriceChanged(sku: String, price: Int)
}

pub type ProductEvent {
  /// Customers can buy the product at this price.
  ProductListed(sku: String, price: Int)
  /// Customers can no longer buy the product.
  ProductDelisted(sku: String)
  /// The shop will never sell the product again.
  ProductArchived(sku: String)
}

pub fn price_events() -> Topic(PriceEvent) {
  tazuna.topic()
}

pub fn product_events() -> Topic(ProductEvent) {
  tazuna.topic()
}

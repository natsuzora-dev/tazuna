import tazuna.{type Topic}

pub type PriceEvent {
  PriceChanged(sku: String, price: Int)
}

pub type ProductEvent {
  ProductListed(sku: String, price: Int)
  ProductDelisted(sku: String)
  ProductArchived(sku: String)
}

pub fn price_events() -> Topic(PriceEvent) {
  tazuna.topic()
}

pub fn product_events() -> Topic(ProductEvent) {
  tazuna.topic()
}

import tazuna.{type Topic}

pub type PriceChanged {
  PriceChanged(sku: String, price: Int)
}

pub fn price_changes() -> Topic(PriceChanged) {
  tazuna.topic()
}

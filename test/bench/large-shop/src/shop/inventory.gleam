//// What inventory tells the others.

import tazuna.{type Id, type Topic}

pub type StockEvent {
  StockReserved(order: Id)
  StockShort(order: Id)
}

pub type AvailabilityEvent {
  OutOfStock(sku: String)
  BackInStock(sku: String)
}

pub fn stock_events() -> Topic(StockEvent) {
  tazuna.topic()
}

pub fn availability_events() -> Topic(AvailabilityEvent) {
  tazuna.topic()
}

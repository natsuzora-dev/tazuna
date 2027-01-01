//// What inventory tells the other services.

import tazuna.{type Id, type Topic}

pub type StockMessage {
  StockHeld(order: Id)
  StockShort(order: Id)
}

pub fn stock_messages() -> Topic(StockMessage) {
  tazuna.topic()
}

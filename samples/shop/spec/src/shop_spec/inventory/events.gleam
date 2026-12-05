//// The events inventory publishes on its source `stock`.

import tazuna.{type Id, type Source}

/// The outcome of holding an order's lines.
pub type StockEvent {
  StockHeld(order: Id)
  StockHoldFailed(order: Id)
}

pub fn stock_events() -> Source(StockEvent) {
  tazuna.source(name: "stock")
}

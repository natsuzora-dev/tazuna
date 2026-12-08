//// The events inventory publishes on its source `stock`, which
//// `inventory/state.stock_events()` names.

import tazuna.{type Id}

pub type StockEvent {
  StockHeld(order: Id)
  StockHoldFailed(order: Id)
}

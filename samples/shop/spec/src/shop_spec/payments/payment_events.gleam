//// The events payments publishes on its source `payment`.

import tazuna.{type Id, type Source}

pub type PaymentEvent {
  ChargeCaptured(order: Id)
  ChargeDeclined(order: Id)
}

pub fn payment_events() -> Source(PaymentEvent) {
  tazuna.source(name: "payment")
}

//// What payments tells the others.

import tazuna.{type Id, type Topic}

/// The outcome of charging an order.
pub type PaymentOutcome {
  ChargeCaptured(order: Id, amount: Int)
  ChargeDeclined(order: Id, reason: String)
  ChargeRefunded(order: Id, amount: Int)
}

pub fn outcomes() -> Topic(PaymentOutcome) {
  tazuna.topic()
}

import tazuna.{type Id, type Topic}

pub type PaymentOutcome {
  ChargeCaptured(order: Id, amount: Int)
  ChargeDeclined(order: Id, reason: String)
  ChargeRefunded(order: Id, amount: Int)
}

pub fn outcomes() -> Topic(PaymentOutcome) {
  tazuna.topic()
}

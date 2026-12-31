//// What payments tells the others.

import tazuna.{type Id, type Topic}

pub type PaymentEvent {
  PaymentTaken(order: Id)
  PaymentFailed(order: Id)
}

pub type RefundEvent {
  RefundIssued(order: Id, amount: Int)
  RefundFailed(order: Id, amount: Int)
}

pub fn payment_events() -> Topic(PaymentEvent) {
  tazuna.topic()
}

pub fn refund_events() -> Topic(RefundEvent) {
  tazuna.topic()
}

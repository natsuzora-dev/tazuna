//// What payments tells the other services, and what they may rest on.

import shop_spec/orders_contract.{PaymentDue}
import tazuna.{type Id, type Past, type Rule, type Topic}
import tazuna/bag
import tazuna/instant.{type Instant}

pub type PaymentMessage {
  PaymentTaken(order: Id, amount: Int)
  PaymentFailed(order: Id)
}

pub fn payment_messages() -> Topic(PaymentMessage) {
  tazuna.topic()
}

pub fn only_what_was_due_is_taken() -> Rule(
  fn(PaymentMessage, Instant, Past) -> Bool,
) {
  tazuna.rule(fn(message: PaymentMessage, _sent_at, past) {
    case message {
      PaymentTaken(order:, amount:) ->
        orders_contract.was_sent(past, PaymentDue(order:, amount:))
      PaymentFailed(..) -> True
    }
  })
}

pub fn was_sent(past: Past, message: PaymentMessage) -> Bool {
  bag.any(tazuna.history(past, payment_messages()), satisfying: fn(sent) {
    sent.message == message
  })
}

//// What orders, payments and the card company tell each other.

import tazuna.{type Id, type Topic}

pub type Charge {
  Charge(order: Id, amount: Int)
}

pub type ChargeReply {
  Charged(charge: Charge)
  Declined(charge: Charge)
}

/// Orders asks payments.
pub fn charges() -> Topic(Charge) {
  tazuna.topic()
}

/// Payments answers.
pub fn charge_replies() -> Topic(ChargeReply) {
  tazuna.topic()
}

pub type TakeMoney {
  TakeMoney(order: Id, amount: Int)
}

pub type CardReply {
  Taken(asked: TakeMoney, receipt: String)
  Refused(asked: TakeMoney)
}

/// Payments asks the card company.
pub fn card_orders() -> Topic(TakeMoney) {
  tazuna.topic()
}

/// The card company answers.
pub fn card_replies() -> Topic(CardReply) {
  tazuna.topic()
}

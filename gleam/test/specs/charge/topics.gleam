import tazuna.{type Id, type Topic}

pub type Charge {
  Charge(order: Id, amount: Int)
}

pub type ChargeReply {
  Charged(charge: Charge)
  Declined(charge: Charge)
}

pub fn charges() -> Topic(Charge) {
  tazuna.topic()
}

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

pub fn card_orders() -> Topic(TakeMoney) {
  tazuna.topic()
}

pub fn card_replies() -> Topic(CardReply) {
  tazuna.topic()
}

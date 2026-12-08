import tazuna.{type Id}

/// A charge at the payment gateway, in cents; the order is the idempotency
/// key, so the gateway drops a retried charge it already took.
pub type Charge {
  Charge(order: Id, amount: Int, currency: String)
}

pub type Receipt {
  Receipt(transaction: String)
}

pub type ChargeRefused {
  CardDeclined(code: String)
  GatewayDown
}

pub type Refund {
  Refund(transaction: String, amount: Int)
}

/// The gateway's fraud score for a customer, from 0 (safe) to 100.
pub type RiskQuestion {
  RiskQuestion(customer: String, amount: Int)
}

pub fn external() -> tazuna.External {
  tazuna.external(owner: PaymentGateway, name: "payment gateway", declarations: [
    tazuna.declare_external_command(charge()),
    tazuna.declare_external_command(refund()),
    tazuna.declare_external_query(risk_score()),
  ])
}

pub fn charge() -> tazuna.ExternalCommand(
  PaymentGateway,
  Charge,
  Receipt,
  ChargeRefused,
) {
  tazuna.external_command(name: "charge")
}

pub fn refund() -> tazuna.ExternalCommand(
  PaymentGateway,
  Refund,
  Nil,
  ChargeRefused,
) {
  tazuna.external_command(name: "refund")
}

pub fn risk_score() -> tazuna.ExternalQuery(PaymentGateway, RiskQuestion, Int) {
  tazuna.external_query(name: "risk score", ensures: fn(_question, score) {
    score >= 0 && score <= 100
  })
}

pub type PaymentGateway {
  PaymentGateway
}

//// The payment gateway, an external that charges, voids and refunds
//// customers, and tells the shop when a customer disputes a charge.

import tazuna

/// A charge at the gateway, in cents. `attempt` is the gateway's
/// idempotency key with the order, so a retried charge is a new one.
pub type Charge {
  Charge(order: tazuna.Id, amount: Int, attempt: Int)
}

pub type Receipt {
  Receipt(transaction: String)
}

pub type ChargeRefusal {
  CardDeclined
  InsufficientFunds
  SuspectedFraud
}

pub type Void {
  Void(order: tazuna.Id, attempt: Int)
}

pub type VoidRefusal {
  AlreadySettled
}

pub type Refund {
  Refund(transaction: String, amount: Int)
}

pub type RefundRefusal {
  RefundWindowClosed
}

/// What the shop sends the card issuer to contest a dispute.
pub type Evidence {
  Evidence(transaction: String, order: tazuna.Id)
}

pub type DisputeOutcome {
  Won
  Lost
}

pub type EvidenceRefusal {
  EvidenceTooLate
}

pub fn dispute_events() -> tazuna.Topic(DisputeEvent) {
  tazuna.topic()
}

pub type DisputeEvent {
  /// The customer's bank disputes the charge of the order.
  DisputeOpened(order: tazuna.Id, transaction: String)
}

pub fn external() -> tazuna.External {
  tazuna.external(name: "payment_gateway", declarations: [
    tazuna.declare_external_command(charge()),
    tazuna.declare_external_command(void()),
    tazuna.declare_external_command(refund()),
    tazuna.declare_external_command(submit_evidence()),
    tazuna.declare_topic(dispute_events()),
  ])
}

pub fn charge() -> tazuna.ExternalCommand(Charge, Receipt, ChargeRefusal) {
  tazuna.external_command()
}

pub fn void() -> tazuna.ExternalCommand(Void, Nil, VoidRefusal) {
  tazuna.external_command()
}

pub fn refund() -> tazuna.ExternalCommand(Refund, Nil, RefundRefusal) {
  tazuna.external_command()
}

pub fn submit_evidence() -> tazuna.ExternalCommand(
  Evidence,
  DisputeOutcome,
  EvidenceRefusal,
) {
  tazuna.external_command()
}

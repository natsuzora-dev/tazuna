//// The payment gateway charges, voids and refunds customers, and tells the
//// shop when a customer disputes a charge.

import tazuna.{type Id, type Past, type Rule, type Topic}
import tazuna/bag
import tazuna/instant.{type Instant}

/// A charge at the gateway, in cents. `attempt` is the gateway's
/// idempotency key with the order, so a retried charge is a new one.
pub type Charge {
  Charge(order: Id, amount: Int, attempt: Int)
}

pub type ChargeRefusal {
  CardDeclined
  InsufficientFunds
  SuspectedFraud
}

pub type ChargeReply {
  Charged(asked: Charge, transaction: String)
  NotCharged(asked: Charge, why: ChargeRefusal)
}

pub type Void {
  Void(order: Id, attempt: Int)
}

pub type VoidRefusal {
  AlreadySettled
}

pub type VoidReply {
  Voided(asked: Void)
  NotVoided(asked: Void, why: VoidRefusal)
}

pub type Refund {
  Refund(order: Id, transaction: String, amount: Int)
}

pub type RefundRefusal {
  RefundWindowClosed
}

pub type RefundReply {
  RefundDone(asked: Refund)
  NotRefunded(asked: Refund, why: RefundRefusal)
}

/// What the shop sends the card issuer to contest a dispute.
pub type Evidence {
  Evidence(transaction: String, order: Id)
}

pub type EvidenceRefusal {
  EvidenceTooLate
}

pub type EvidenceReply {
  DisputeWon(asked: Evidence)
  DisputeLost(asked: Evidence)
  EvidenceRefused(asked: Evidence, why: EvidenceRefusal)
}

pub type DisputeEvent {
  /// The customer's bank disputes the charge of the order.
  DisputeOpened(order: Id, transaction: String)
}

pub fn charges() -> Topic(Charge) {
  tazuna.topic()
}

pub fn charge_replies() -> Topic(ChargeReply) {
  tazuna.topic()
}

pub fn voids() -> Topic(Void) {
  tazuna.topic()
}

pub fn void_replies() -> Topic(VoidReply) {
  tazuna.topic()
}

pub fn refunds() -> Topic(Refund) {
  tazuna.topic()
}

pub fn refund_replies() -> Topic(RefundReply) {
  tazuna.topic()
}

pub fn evidence() -> Topic(Evidence) {
  tazuna.topic()
}

pub fn evidence_replies() -> Topic(EvidenceReply) {
  tazuna.topic()
}

pub fn dispute_events() -> Topic(DisputeEvent) {
  tazuna.topic()
}

/// It may never answer, so it owes no deadline.
pub fn external() -> tazuna.External {
  tazuna.external(
    "payment_gateway",
    inputs: [
      tazuna.receives(from: charges()),
      tazuna.receives(from: voids()),
      tazuna.receives(from: refunds()),
      tazuna.receives(from: evidence()),
    ],
    outputs: [
      tazuna.sends(to: charge_replies(), promises: [only_asked_charges()]),
      tazuna.sends(to: void_replies(), promises: [only_asked_voids()]),
      tazuna.sends(to: refund_replies(), promises: [only_asked_refunds()]),
      tazuna.sends(to: evidence_replies(), promises: [only_sent_evidence()]),
      tazuna.sends(to: dispute_events(), promises: []),
    ],
    deadlines: [],
  )
}

fn only_asked_charges() -> Rule(fn(ChargeReply, Instant, Past) -> Bool) {
  tazuna.rule(fn(reply: ChargeReply, _sent_at, past) {
    bag.any(tazuna.history(past, charges()), satisfying: fn(sent) {
      sent.message == reply.asked
    })
  })
}

fn only_asked_voids() -> Rule(fn(VoidReply, Instant, Past) -> Bool) {
  tazuna.rule(fn(reply: VoidReply, _sent_at, past) {
    bag.any(tazuna.history(past, voids()), satisfying: fn(sent) {
      sent.message == reply.asked
    })
  })
}

fn only_asked_refunds() -> Rule(fn(RefundReply, Instant, Past) -> Bool) {
  tazuna.rule(fn(reply: RefundReply, _sent_at, past) {
    bag.any(tazuna.history(past, refunds()), satisfying: fn(sent) {
      sent.message == reply.asked
    })
  })
}

fn only_sent_evidence() -> Rule(fn(EvidenceReply, Instant, Past) -> Bool) {
  tazuna.rule(fn(reply: EvidenceReply, _sent_at, past) {
    bag.any(tazuna.history(past, evidence()), satisfying: fn(sent) {
      sent.message == reply.asked
    })
  })
}

import tazuna.{type Id, type Past, type Rule, type Topic}
import tazuna/bag
import tazuna/instant.{type Instant}

/// A charge in cents. The order is the idempotency key, so the gateway drops
/// a retried charge it already took.
pub type Charge {
  Charge(order: Id, amount: Int, currency: String)
}

pub type ChargeReply {
  Charged(asked: Charge, transaction: String)
  NotCharged(asked: Charge, why: ChargeRefused)
}

pub type ChargeRefused {
  CardDeclined(code: String)
  GatewayDown
}

pub type Refund {
  Refund(order: Id, transaction: String, amount: Int)
}

pub type RefundReply {
  RefundDone(asked: Refund)
  NotRefunded(asked: Refund, why: ChargeRefused)
}

pub type RiskQuestion {
  RiskQuestion(order: Id, customer: String, amount: Int)
}

/// The gateway's fraud score for a customer, from 0 (safe) to 100.
pub type RiskScore {
  RiskScore(asked: RiskQuestion, score: Int)
}

pub fn charges() -> Topic(Charge) {
  tazuna.topic()
}

pub fn charge_replies() -> Topic(ChargeReply) {
  tazuna.topic()
}

pub fn refunds() -> Topic(Refund) {
  tazuna.topic()
}

pub fn refund_replies() -> Topic(RefundReply) {
  tazuna.topic()
}

pub fn risk_questions() -> Topic(RiskQuestion) {
  tazuna.topic()
}

pub fn risk_scores() -> Topic(RiskScore) {
  tazuna.topic()
}

/// It may never answer, so it owes no deadline.
pub fn external() -> tazuna.External {
  tazuna.external(
    "payment_gateway",
    inputs: [
      tazuna.receives(from: charges()),
      tazuna.receives(from: refunds()),
      tazuna.receives(from: risk_questions()),
    ],
    outputs: [
      tazuna.sends(to: charge_replies(), promises: [only_asked_charges()]),
      tazuna.sends(to: refund_replies(), promises: [only_asked_refunds()]),
      tazuna.sends(to: risk_scores(), promises: [
        only_asked_scores(),
        a_score_is_0_to_100(),
      ]),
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

fn only_asked_refunds() -> Rule(fn(RefundReply, Instant, Past) -> Bool) {
  tazuna.rule(fn(reply: RefundReply, _sent_at, past) {
    bag.any(tazuna.history(past, refunds()), satisfying: fn(sent) {
      sent.message == reply.asked
    })
  })
}

fn only_asked_scores() -> Rule(fn(RiskScore, Instant, Past) -> Bool) {
  tazuna.rule(fn(reply: RiskScore, _sent_at, past) {
    bag.any(tazuna.history(past, risk_questions()), satisfying: fn(sent) {
      sent.message == reply.asked
    })
  })
}

fn a_score_is_0_to_100() -> Rule(fn(RiskScore, Instant, Past) -> Bool) {
  tazuna.rule(fn(reply: RiskScore, _sent_at, _past) {
    reply.score >= 0 && reply.score <= 100
  })
}

//// Payments' commands, with why they refuse.

import shop/payments/state.{
  type Data, type Dispute, type Event, ChargeRetried, Charging, Declined,
  DisputeConceded, EvidenceSubmitted, ManualRefundRecorded, Open, RefundStarted,
  Refused, max_attempts, time_to_answer,
}
import shop/shared.{type Caller, Customer, Staff, refuse}
import tazuna.{type Ask, type Change, type Id, type Input, type Rule, type Step}
import tazuna/instant
import tazuna/table

pub type Refusal {
  NoSuchPayment
  NotDeclined
  OrderCancelled
  TooManyAttempts
  NotRefused
  NoSuchDispute
  DisputeNotOpen
}

pub fn retry_payment() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Customer },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), step: Step) {
      use found <- table.lookup(data.payments, ask.what, or: NoSuchPayment)
      use <- refuse(unless: found.status == Declined, with: NotDeclined)
      use <- refuse(unless: !found.cancelled, with: OrderCancelled)
      use <- refuse(unless: found.attempt < max_attempts, with: TooManyAttempts)
      Ok([
        ChargeRetried(
          order: ask.what,
          amount: found.amount,
          attempt: found.attempt + 1,
          answer_by: instant.add(step.now, time_to_answer()),
        ),
      ])
    },
    ensures: [a_retried_payment_is_charging()],
  )
}

fn a_retried_payment_is_charging() -> Rule(
  fn(Change(Data), Ask(Caller, Id), Step) -> Bool,
) {
  tazuna.rule(fn(data: Change(Data), ask: Ask(Caller, Id), _step) {
    case table.get(data.after.payments, ask.what) {
      Ok(found) -> found.status == Charging
      Error(Nil) -> False
    }
  })
}

pub fn retry_refund() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), _step) {
      use found <- table.lookup(data.payments, ask.what, or: NoSuchPayment)
      case found.status {
        Refused(transaction:) ->
          Ok([
            RefundStarted(
              order: ask.what,
              transaction:,
              amount: found.amount - found.refunded,
            ),
          ])
        _ -> Error(NotRefused)
      }
    },
    ensures: [],
  )
}

/// Staff refunded the customer outside the gateway, by bank transfer.
pub fn record_manual_refund() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), _step) {
      use found <- table.lookup(data.payments, ask.what, or: NoSuchPayment)
      case found.status {
        Refused(..) -> Ok([ManualRefundRecorded(order: ask.what)])
        _ -> Error(NotRefused)
      }
    },
    ensures: [],
  )
}

fn open_dispute_of(
  data: Data,
  order: Id,
  then: fn(Dispute) -> Result(List(Event), Refusal),
) -> Result(List(Event), Refusal) {
  use dispute <- table.lookup(data.disputes, order, or: NoSuchDispute)
  use <- refuse(unless: dispute.status == Open, with: DisputeNotOpen)
  then(dispute)
}

pub fn contest_dispute() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), _step) {
      use dispute <- open_dispute_of(data, ask.what)
      Ok([
        EvidenceSubmitted(order: ask.what, transaction: dispute.transaction),
      ])
    },
    ensures: [],
  )
}

pub fn concede_dispute() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), _step) {
      use _dispute <- open_dispute_of(data, ask.what)
      Ok([DisputeConceded(order: ask.what)])
    },
    ensures: [],
  )
}

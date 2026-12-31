//// Payments' data, the events that write them, and the rules they keep.

import tazuna.{type Id, type OwnPast, type Rule}
import tazuna/duration.{type Duration}
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

pub type Status {
  Charging
  Captured(transaction: String)
  Declined
  /// The charge took too long, and payments asked the gateway to void it.
  Voiding
  Voided
  Refunding(transaction: String)
  Refunded
  /// The gateway refused the refund; staff retry it or refund by hand.
  Refused(transaction: String)
  Disputed(transaction: String)
  ChargedBack
}

/// A charge for one order: the amount in cents, where it stands, whether
/// the order was cancelled, the cents refunded and being refunded, which
/// attempt at the gateway this is, and by when the gateway must answer it.
pub type Payment {
  Payment(
    amount: Int,
    status: Status,
    cancelled: Bool,
    refunded: Int,
    refunding: Int,
    attempt: Int,
    answer_by: Instant,
  )
}

pub type DisputeStatus {
  Open
  EvidenceSent
  Won
  Lost
  Conceded
}

/// A customer's dispute of a captured charge, to answer by `respond_by`.
pub type Dispute {
  Dispute(transaction: String, status: DisputeStatus, respond_by: Instant)
}

pub type Data {
  Data(payments: Table(Id, Payment), disputes: Table(Id, Dispute))
}

pub type Event {
  /// The first charge of an order, or another attempt at it.
  ChargeStarted(order: Id, amount: Int, answer_by: Instant)
  ChargeRetried(order: Id, amount: Int, attempt: Int, answer_by: Instant)
  ChargeCaptured(order: Id, transaction: String)
  ChargeDeclined(order: Id)
  VoidStarted(order: Id, attempt: Int)
  ChargeVoided(order: Id)
  OrderGivenUp(order: Id)
  RefundStarted(order: Id, transaction: String, amount: Int)
  RefundCompleted(order: Id, amount: Int)
  RefundRefused(order: Id, amount: Int)
  ManualRefundRecorded(order: Id)
  DisputeRecorded(order: Id, transaction: String, respond_by: Instant)
  EvidenceSubmitted(order: Id, transaction: String)
  DisputeWon(order: Id)
  DisputeLost(order: Id)
  DisputeConceded(order: Id)
}

pub const max_attempts: Int = 3

/// How long the gateway may take to answer a charge before payments voids it.
pub fn time_to_answer() -> Duration {
  duration.minutes(10)
}

pub fn time_to_respond() -> Duration {
  duration.hours(168)
}

pub fn apply(data: Data, event: Event) -> Data {
  case event {
    ChargeStarted(order:, amount:, answer_by:) -> {
      let new =
        Payment(
          amount:,
          status: Charging,
          cancelled: False,
          refunded: 0,
          refunding: 0,
          attempt: 1,
          answer_by:,
        )
      Data(..data, payments: table.insert(data.payments, order, new))
    }
    ChargeRetried(order:, attempt:, answer_by:, ..) ->
      update(data, order, fn(payment) {
        Payment(..payment, status: Charging, attempt:, answer_by:)
      })
    ChargeCaptured(order:, transaction:) ->
      set_status(data, order, Captured(transaction:))
    ChargeDeclined(order:) -> set_status(data, order, Declined)
    VoidStarted(order:, ..) -> set_status(data, order, Voiding)
    ChargeVoided(order:) -> set_status(data, order, Voided)
    OrderGivenUp(order:) ->
      update(data, order, fn(payment) { Payment(..payment, cancelled: True) })
    RefundStarted(order:, transaction:, amount:) ->
      update(data, order, fn(payment) {
        Payment(..payment, status: Refunding(transaction:), refunding: amount)
      })
    RefundCompleted(order:, ..) ->
      update(data, order, fn(payment) {
        case payment.status {
          Refunding(transaction:) -> {
            let refunded = payment.refunded + payment.refunding
            let status = case refunded == payment.amount {
              True -> Refunded
              False -> Captured(transaction:)
            }
            Payment(..payment, status:, refunded:, refunding: 0)
          }
          _ -> payment
        }
      })
    RefundRefused(order:, ..) ->
      update(data, order, fn(payment) {
        case payment.status {
          Refunding(transaction:) ->
            Payment(..payment, status: Refused(transaction:), refunding: 0)
          _ -> payment
        }
      })
    ManualRefundRecorded(order:) ->
      update(data, order, fn(payment) {
        Payment(..payment, status: Refunded, refunded: payment.amount)
      })
    DisputeRecorded(order:, transaction:, respond_by:) -> {
      let new = Dispute(transaction:, status: Open, respond_by:)
      let data = set_status(data, order, Disputed(transaction:))
      Data(..data, disputes: table.insert(data.disputes, order, new))
    }
    EvidenceSubmitted(order:, ..) -> set_dispute(data, order, EvidenceSent)
    DisputeWon(order:) -> {
      let data =
        update(data, order, fn(payment) {
          case payment.status {
            Disputed(transaction:) ->
              Payment(..payment, status: Captured(transaction:))
            _ -> payment
          }
        })
      set_dispute(data, order, Won)
    }
    DisputeLost(order:) ->
      set_dispute(set_status(data, order, ChargedBack), order, Lost)
    DisputeConceded(order:) ->
      set_dispute(set_status(data, order, ChargedBack), order, Conceded)
  }
}

fn set_status(data: Data, order: Id, status: Status) -> Data {
  update(data, order, fn(payment) { Payment(..payment, status:) })
}

fn update(data: Data, order: Id, change: fn(Payment) -> Payment) -> Data {
  case table.get(data.payments, order) {
    Ok(found) ->
      Data(..data, payments: table.insert(data.payments, order, change(found)))
    Error(Nil) -> data
  }
}

fn set_dispute(data: Data, order: Id, status: DisputeStatus) -> Data {
  case table.get(data.disputes, order) {
    Ok(found) ->
      Data(
        ..data,
        disputes: table.insert(data.disputes, order, Dispute(..found, status:)),
      )
    Error(Nil) -> data
  }
}

type Always =
  Rule(fn(Data, OwnPast(Event)) -> Bool)

pub fn every_amount_is_positive() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.payments, satisfying: fn(_order, found) { found.amount > 0 })
  })
}

pub fn no_cancelled_order_keeps_its_money() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.payments, satisfying: fn(_order, found) {
      case found {
        Payment(status: Captured(..), cancelled: True, ..) -> False
        _ -> True
      }
    })
  })
}

pub fn no_refund_exceeds_the_charge() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.payments, satisfying: fn(_order, found) {
      found.refunded >= 0
      && found.refunding >= 0
      && found.refunded + found.refunding <= found.amount
    })
  })
}

pub fn a_captured_payment_has_money_left_to_refund() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.payments, satisfying: fn(_order, found) {
      case found.status {
        Captured(..) -> found.refunded < found.amount
        _ -> True
      }
    })
  })
}

pub fn only_a_refunded_payment_has_nothing_left_to_refund() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.payments, satisfying: fn(_order, found) {
      found.status == Refunded || found.refunded < found.amount
    })
  })
}

pub fn only_a_refunding_payment_has_a_refund_in_flight() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.payments, satisfying: fn(_order, found) {
      case found.status {
        Refunding(..) -> found.refunding > 0
        _ -> found.refunding == 0
      }
    })
  })
}

pub fn every_attempt_is_1_to_the_most_allowed() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.payments, satisfying: fn(_order, found) {
      found.attempt >= 1 && found.attempt <= max_attempts
    })
  })
}

pub fn every_dispute_is_of_a_payment() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.disputes, satisfying: fn(order, _dispute) {
      table.get(data.payments, order) != Error(Nil)
    })
  })
}

pub fn an_open_dispute_holds_its_payment() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.disputes, satisfying: fn(order, dispute) {
      case dispute.status, table.get(data.payments, order) {
        Open, Ok(found) | EvidenceSent, Ok(found) ->
          found.status == Disputed(transaction: dispute.transaction)
        _, _ -> True
      }
    })
  })
}

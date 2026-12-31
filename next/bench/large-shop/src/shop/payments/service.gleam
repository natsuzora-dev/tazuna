//// Payments: charges customers at the payment gateway, refunds them, and
//// answers their disputes.

import gleam/option.{type Option, None, Some}
import shop/orders.{
  type AfterSaleEvent, type OrderEvent, OrderWithdrawn, PaymentDue, RefundDue,
}
import shop/payment_gateway.{
  type ChargeReply, type DisputeEvent, type EvidenceReply, type RefundReply,
  type VoidReply, Charge, Charged, Evidence, NotCharged, NotRefunded, Refund,
  RefundDone, Void,
}
import shop/payments.{PaymentFailed, PaymentTaken, RefundFailed, RefundIssued}
import shop/payments/commands
import shop/payments/queries
import shop/payments/state.{
  type Data, type Dispute, type Event, type Payment, Captured, ChargeCaptured,
  ChargeDeclined, ChargeRetried, ChargeStarted, ChargeVoided, Charging, Data,
  Declined, DisputeConceded, DisputeLost, DisputeRecorded, DisputeWon,
  EvidenceSent, EvidenceSubmitted, Open, OrderGivenUp, Payment, RefundCompleted,
  RefundRefused, RefundStarted, Refunding, VoidStarted, Voided, Voiding,
  time_to_answer, time_to_respond,
}
import tazuna.{
  type Id, type Input, type Output, type Row, type Service, type Step, AtMost,
  NoLimit,
}
import tazuna/bag
import tazuna/duration
import tazuna/instant.{type Instant}
import tazuna/table

pub fn service() -> Service {
  tazuna.service(
    "payments",
    start: Data(payments: table.new(), disputes: table.new()),
    apply: state.apply,
    inputs: [
      commands.retry_payment(),
      commands.retry_refund(),
      commands.record_manual_refund(),
      commands.contest_dispute(),
      commands.concede_dispute(),
      queries.payment_status(),
      queries.refundable_amount(),
      queries.dispute_status(),
      hear_order(),
      hear_after_sale(),
      hear_charge(),
      hear_void(),
      hear_refund(),
      hear_dispute(),
      hear_evidence(),
      charge_is_not_answered(),
      dispute_is_not_answered(),
    ],
    outputs: [
      tell_payments(),
      tell_refunds(),
      ask_charge(),
      ask_void(),
      ask_refund(),
      send_evidence(),
    ],
    always: [
      state.every_amount_is_positive(),
      state.no_cancelled_order_keeps_its_money(),
      state.no_refund_exceeds_the_charge(),
      state.a_captured_payment_has_money_left_to_refund(),
      state.only_a_refunded_payment_has_nothing_left_to_refund(),
      state.only_a_refunding_payment_has_a_refund_in_flight(),
      state.every_attempt_is_1_to_the_most_allowed(),
      state.every_dispute_is_of_a_payment(),
      state.an_open_dispute_holds_its_payment(),
    ],
    deadlines: [],
    own_deadlines: [],
  )
}

fn hear_order() -> Input(Data, Event) {
  tazuna.on_message(
    from: orders.order_events(),
    late_by: NoLimit,
    events: fn(data: Data, news: OrderEvent, step: Step) {
      case news {
        PaymentDue(order:, amount:) ->
          case table.get(data.payments, order) == Error(Nil) && amount > 0 {
            True -> {
              let answer_by = instant.add(step.now, time_to_answer())
              [ChargeStarted(order:, amount:, answer_by:)]
            }
            False -> []
          }
        OrderWithdrawn(order:) ->
          case table.get(data.payments, order) {
            Ok(Payment(status: Charging, attempt:, ..)) -> [
              OrderGivenUp(order:),
              VoidStarted(order:, attempt:),
            ]
            Ok(found) -> [
              OrderGivenUp(order:),
              ..refund_if_cancelled(order, Payment(..found, cancelled: True))
            ]
            Error(Nil) -> []
          }
        _ -> []
      }
    },
  )
}

/// Refunds what is left of a cancelled order's charge.
fn refund_if_cancelled(order: Id, payment: Payment) -> List(Event) {
  case payment.status, payment.cancelled {
    Captured(transaction:), True -> {
      let amount = payment.amount - payment.refunded
      [RefundStarted(order:, transaction:, amount:)]
    }
    _, _ -> []
  }
}

/// The event, and the refund that is due once it leaves a cancelled order
/// with its money.
fn then_refund(data: Data, order: Id, event: Event) -> List(Event) {
  case table.get(state.apply(data, event).payments, order) {
    Ok(after) -> [event, ..refund_if_cancelled(order, after)]
    Error(Nil) -> [event]
  }
}

/// Refunds part of a charge, for a partial refund or a return.
fn hear_after_sale() -> Input(Data, Event) {
  tazuna.on_message(
    from: orders.after_sale_events(),
    late_by: NoLimit,
    events: fn(data: Data, news: AfterSaleEvent, _step) {
      case news {
        RefundDue(order:, amount:) ->
          case table.get(data.payments, order) {
            Ok(Payment(status: Captured(transaction:), ..) as found)
              if amount > 0 && amount <= found.amount - found.refunded
            -> [RefundStarted(order:, transaction:, amount:)]
            _ -> []
          }
        _ -> []
      }
    },
  )
}

/// A charge may be captured after payments gave it up.
fn hear_charge() -> Input(Data, Event) {
  tazuna.on_message(
    from: payment_gateway.charge_replies(),
    late_by: NoLimit,
    events: fn(data: Data, reply: ChargeReply, _step) {
      let order = reply.asked.order
      case table.get(data.payments, order), reply {
        Ok(found), Charged(transaction:, ..)
          if found.status == Charging
          || found.status == Voiding
          || found.status == Voided
          || found.status == Declined
        -> then_refund(data, order, ChargeCaptured(order:, transaction:))
        Ok(found), NotCharged(..) if found.status == Charging -> [
          ChargeDeclined(order:),
        ]
        _, _ -> []
      }
    },
  )
}

fn hear_void() -> Input(Data, Event) {
  tazuna.on_message(
    from: payment_gateway.void_replies(),
    late_by: NoLimit,
    events: fn(data: Data, reply: VoidReply, _step) {
      let order = reply.asked.order
      case table.get(data.payments, order), reply {
        Ok(Payment(status: Voiding, ..)), payment_gateway.Voided(..) -> [
          ChargeVoided(order:),
        ]
        _, _ -> []
      }
    },
  )
}

fn hear_refund() -> Input(Data, Event) {
  tazuna.on_message(
    from: payment_gateway.refund_replies(),
    late_by: NoLimit,
    events: fn(data: Data, reply: RefundReply, _step) {
      let order = reply.asked.order
      case table.get(data.payments, order), reply {
        Ok(Payment(status: Refunding(..), refunding: amount, ..)),
          RefundDone(..)
        -> then_refund(data, order, RefundCompleted(order:, amount:))
        Ok(Payment(status: Refunding(..), refunding: amount, ..)),
          NotRefunded(..)
        -> [RefundRefused(order:, amount:)]
        _, _ -> []
      }
    },
  )
}

/// The notice comes from outside, so its transaction must be the one that
/// payments captured.
fn hear_dispute() -> Input(Data, Event) {
  tazuna.on_message(
    from: payment_gateway.dispute_events(),
    late_by: NoLimit,
    events: fn(data: Data, news: DisputeEvent, step: Step) {
      let payment_gateway.DisputeOpened(order:, transaction:) = news
      case table.get(data.payments, order), table.get(data.disputes, order) {
        Ok(found), Error(Nil) if found.status == Captured(transaction:) -> {
          let respond_by = instant.add(step.now, time_to_respond())
          [DisputeRecorded(order:, transaction:, respond_by:)]
        }
        _, _ -> []
      }
    },
  )
}

fn hear_evidence() -> Input(Data, Event) {
  tazuna.on_message(
    from: payment_gateway.evidence_replies(),
    late_by: NoLimit,
    events: fn(data: Data, reply: EvidenceReply, _step) {
      let order = reply.asked.order
      case table.get(data.disputes, order) {
        Ok(found) if found.status == EvidenceSent ->
          case reply {
            payment_gateway.DisputeWon(..) ->
              then_refund(data, order, DisputeWon(order:))
            _ -> [DisputeLost(order:)]
          }
        _ -> []
      }
    },
  )
}

fn charge_is_not_answered() -> Input(Data, Event) {
  tazuna.on_timer(
    rows: fn(data: Data) { data.payments },
    due: fn(payment: Payment) -> Option(Instant) {
      case payment.status {
        Charging -> Some(payment.answer_by)
        _ -> None
      }
    },
    late_by: AtMost(duration.minutes(1)),
    events: fn(_data, row: Row(Id, Payment), _step) {
      [VoidStarted(order: row.key, attempt: row.value.attempt)]
    },
  )
}

/// Concedes a dispute nobody answered in time.
fn dispute_is_not_answered() -> Input(Data, Event) {
  tazuna.on_timer(
    rows: fn(data: Data) { data.disputes },
    due: fn(dispute: Dispute) -> Option(Instant) {
      case dispute.status {
        Open -> Some(dispute.respond_by)
        _ -> None
      }
    },
    late_by: AtMost(duration.minutes(1)),
    events: fn(_data, row: Row(Id, Dispute), _step) {
      [DisputeConceded(order: row.key)]
    },
  )
}

fn tell_payments() -> Output(Data, Event) {
  tazuna.send(
    to: payments.payment_events(),
    messages: fn(event) {
      bag.from_list(case event {
        ChargeCaptured(order:, ..) -> [PaymentTaken(order:)]
        ChargeDeclined(order:) | ChargeVoided(order:) -> [PaymentFailed(order:)]
        _ -> []
      })
    },
    promises: [],
  )
}

fn tell_refunds() -> Output(Data, Event) {
  tazuna.send(
    to: payments.refund_events(),
    messages: fn(event) {
      bag.from_list(case event {
        RefundCompleted(order:, amount:) -> [RefundIssued(order:, amount:)]
        RefundRefused(order:, amount:) -> [RefundFailed(order:, amount:)]
        _ -> []
      })
    },
    promises: [],
  )
}

fn ask_charge() -> Output(Data, Event) {
  tazuna.send(
    to: payment_gateway.charges(),
    messages: fn(event) {
      bag.from_list(case event {
        ChargeStarted(order:, amount:, ..) -> [
          Charge(order:, amount:, attempt: 1),
        ]
        ChargeRetried(order:, amount:, attempt:, ..) -> [
          Charge(order:, amount:, attempt:),
        ]
        _ -> []
      })
    },
    promises: [],
  )
}

fn ask_void() -> Output(Data, Event) {
  tazuna.send(
    to: payment_gateway.voids(),
    messages: fn(event) {
      bag.from_list(case event {
        VoidStarted(order:, attempt:) -> [Void(order:, attempt:)]
        _ -> []
      })
    },
    promises: [],
  )
}

fn ask_refund() -> Output(Data, Event) {
  tazuna.send(
    to: payment_gateway.refunds(),
    messages: fn(event) {
      bag.from_list(case event {
        RefundStarted(order:, transaction:, amount:) -> [
          Refund(order:, transaction:, amount:),
        ]
        _ -> []
      })
    },
    promises: [],
  )
}

fn send_evidence() -> Output(Data, Event) {
  tazuna.send(
    to: payment_gateway.evidence(),
    messages: fn(event) {
      bag.from_list(case event {
        EvidenceSubmitted(order:, transaction:) -> [
          Evidence(transaction:, order:),
        ]
        _ -> []
      })
    },
    promises: [],
  )
}

//// The events that write payments' data, and the rules the data keep.

import shop/orders
import shop/payment_gateway
import shop/payments
import tazuna
import tazuna/duration
import tazuna/instant
import tazuna/table

pub type Event {
  ChargeStarted(order: tazuna.Id, amount: Int)
  ChargeRetried(order: tazuna.Id, attempt: Int)
  ChargeCaptured(order: tazuna.Id, transaction: String)
  ChargeDeclined(order: tazuna.Id)
  VoidStarted(order: tazuna.Id)
  ChargeVoided(order: tazuna.Id)
  RefundStarted(order: tazuna.Id, transaction: String, amount: Int)
  RefundCompleted(order: tazuna.Id)
  RefundRefused(order: tazuna.Id)
  ManualRefundRecorded(order: tazuna.Id)
  DisputeRecorded(order: tazuna.Id, transaction: String)
  EvidenceSubmitted(order: tazuna.Id)
  DisputeWon(order: tazuna.Id)
  DisputeLost(order: tazuna.Id)
  DisputeConceded(order: tazuna.Id)
  OrderNews(news: orders.OrderEvent)
  AfterSaleNews(news: orders.AfterSaleEvent)
  DisputeNews(news: payment_gateway.DisputeEvent)
}

pub const max_attempts: Int = 3

/// How long the gateway may take to answer a charge before payments voids it.
pub fn time_to_answer() -> duration.Duration {
  duration.minutes(10)
}

pub fn time_to_respond() -> duration.Duration {
  duration.hours(168)
}

pub fn apply(
  ctx: tazuna.ApplyContext(payments.Data),
  event: Event,
) -> payments.Data {
  let data = ctx.data
  case event {
    ChargeStarted(order:, amount:) ->
      payments.Data(
        ..data,
        payments: table.insert(
          data.payments,
          order,
          payments.Payment(
            amount:,
            status: payments.Charging,
            cancelled: False,
            refunded: 0,
            refunding: 0,
            attempt: 1,
            answer_by: instant.add(ctx.now, time_to_answer()),
          ),
        ),
      )
    ChargeRetried(order:, attempt:) ->
      update(data, order, fn(payment) {
        payments.Payment(
          ..payment,
          status: payments.Charging,
          attempt:,
          answer_by: instant.add(ctx.now, time_to_answer()),
        )
      })
    ChargeCaptured(order:, transaction:) ->
      update(data, order, fn(payment) {
        case payment.status {
          payments.Charging
          | payments.Voiding
          | payments.Voided
          | payments.Declined ->
            payments.Payment(..payment, status: payments.Captured(transaction:))
          _ -> payment
        }
      })
    ChargeDeclined(order:) ->
      update(data, order, fn(payment) {
        case payment.status {
          payments.Charging ->
            payments.Payment(..payment, status: payments.Declined)
          _ -> payment
        }
      })
    VoidStarted(order:) ->
      update(data, order, fn(payment) {
        payments.Payment(..payment, status: payments.Voiding)
      })
    ChargeVoided(order:) ->
      update(data, order, fn(payment) {
        case payment.status {
          payments.Voiding ->
            payments.Payment(..payment, status: payments.Voided)
          _ -> payment
        }
      })
    RefundStarted(order:, transaction:, amount:) ->
      update(data, order, fn(payment) {
        payments.Payment(
          ..payment,
          status: payments.Refunding(transaction:),
          refunding: amount,
        )
      })
    RefundCompleted(order:) ->
      update(data, order, fn(payment) {
        case payment.status {
          payments.Refunding(transaction:) -> {
            let refunded = payment.refunded + payment.refunding
            let status = case refunded == payment.amount {
              True -> payments.Refunded
              False -> payments.Captured(transaction:)
            }
            payments.Payment(..payment, status:, refunded:, refunding: 0)
          }
          _ -> payment
        }
      })
    RefundRefused(order:) ->
      update(data, order, fn(payment) {
        case payment.status {
          payments.Refunding(transaction:) ->
            payments.Payment(
              ..payment,
              status: payments.Refused(transaction:),
              refunding: 0,
            )
          _ -> payment
        }
      })
    ManualRefundRecorded(order:) ->
      update(data, order, fn(payment) {
        payments.Payment(
          ..payment,
          status: payments.Refunded,
          refunded: payment.amount,
        )
      })
    DisputeRecorded(order:, transaction:) -> {
      let data =
        update(data, order, fn(payment) {
          payments.Payment(..payment, status: payments.Disputed(transaction:))
        })
      payments.Data(
        ..data,
        disputes: table.insert(
          data.disputes,
          order,
          payments.Dispute(
            transaction:,
            status: payments.Open,
            respond_by: instant.add(ctx.now, time_to_respond()),
          ),
        ),
      )
    }
    EvidenceSubmitted(order:) -> set_dispute(data, order, payments.EvidenceSent)
    DisputeWon(order:) -> {
      let data =
        update(data, order, fn(payment) {
          case payment.status {
            payments.Disputed(transaction:) ->
              payments.Payment(
                ..payment,
                status: payments.Captured(transaction:),
              )
            _ -> payment
          }
        })
      set_dispute(data, order, payments.Won)
    }
    DisputeLost(order:) -> charge_back(data, order, payments.Lost)
    DisputeConceded(order:) -> charge_back(data, order, payments.Conceded)
    OrderNews(news: orders.OrderWithdrawn(order:)) ->
      update(data, order, fn(payment) {
        payments.Payment(..payment, cancelled: True)
      })
    OrderNews(..) | AfterSaleNews(..) | DisputeNews(..) -> data
  }
}

fn charge_back(
  data: payments.Data,
  order: tazuna.Id,
  outcome: payments.DisputeStatus,
) -> payments.Data {
  let data =
    update(data, order, fn(payment) {
      payments.Payment(..payment, status: payments.ChargedBack)
    })
  set_dispute(data, order, outcome)
}

fn update(
  data: payments.Data,
  order: tazuna.Id,
  change: fn(payments.Payment) -> payments.Payment,
) -> payments.Data {
  case table.get(data.payments, order) {
    Ok(found) ->
      payments.Data(
        ..data,
        payments: table.insert(data.payments, order, change(found)),
      )
    Error(Nil) -> data
  }
}

fn set_dispute(
  data: payments.Data,
  order: tazuna.Id,
  status: payments.DisputeStatus,
) -> payments.Data {
  case table.get(data.disputes, order) {
    Ok(found) ->
      payments.Data(
        ..data,
        disputes: table.insert(
          data.disputes,
          order,
          payments.Dispute(..found, status:),
        ),
      )
    Error(Nil) -> data
  }
}

/// Whether the dispute of an order still waits for the shop's answer.
pub fn is_answerable(status: payments.DisputeStatus) -> Bool {
  status == payments.Open
}

pub fn invariants() -> List(tazuna.Rule(payments.Data)) {
  [
    tazuna.rule("every_amount_is_positive", fn(data: payments.Data) {
      table.all(data.payments, satisfying: fn(_order, found) {
        found.amount > 0
      })
    }),
    tazuna.rule("no_cancelled_order_keeps_its_money", fn(data: payments.Data) {
      table.all(data.payments, satisfying: fn(_order, found) {
        case found {
          payments.Payment(status: payments.Captured(..), cancelled: True, ..) ->
            False
          _ -> True
        }
      })
    }),
    tazuna.rule("no_refund_exceeds_the_charge", fn(data: payments.Data) {
      table.all(data.payments, satisfying: fn(_order, found) {
        found.refunded >= 0
        && found.refunding >= 0
        && found.refunded + found.refunding <= found.amount
      })
    }),
    tazuna.rule(
      "a_captured_payment_has_money_left_to_refund",
      fn(data: payments.Data) {
        table.all(data.payments, satisfying: fn(_order, found) {
          case found.status {
            payments.Captured(..) -> found.refunded < found.amount
            _ -> True
          }
        })
      },
    ),
    tazuna.rule(
      "only_a_refunding_payment_has_a_refund_in_flight",
      fn(data: payments.Data) {
        table.all(data.payments, satisfying: fn(_order, found) {
          case found.status {
            payments.Refunding(..) -> found.refunding > 0
            _ -> found.refunding == 0
          }
        })
      },
    ),
    tazuna.rule(
      "every_attempt_is_1_to_the_most_allowed",
      fn(data: payments.Data) {
        table.all(data.payments, satisfying: fn(_order, found) {
          found.attempt >= 1 && found.attempt <= max_attempts
        })
      },
    ),
    tazuna.rule("every_dispute_is_of_a_payment", fn(data: payments.Data) {
      table.all(data.disputes, satisfying: fn(order, _dispute) {
        table.get(data.payments, order) != Error(Nil)
      })
    }),
    tazuna.rule("an_open_dispute_holds_its_payment", fn(data: payments.Data) {
      table.all(data.disputes, satisfying: fn(order, dispute) {
        case dispute.status, table.get(data.payments, order) {
          payments.Open, Ok(found) | payments.EvidenceSent, Ok(found) ->
            found.status == payments.Disputed(transaction: dispute.transaction)
          _, _ -> True
        }
      })
    }),
  ]
}

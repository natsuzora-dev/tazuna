//// Payments' commands, with the inputs they take and the rejections they give.

import shop_spec/payments
import shop_spec/payments/state
import tazuna
import tazuna/table

pub type Rejection {
  NoSuchPayment
  NotCaptured
  AlreadyCharged
  AmountNotPositive
}

pub type PaymentRequest {
  PaymentRequest(order: tazuna.Id, amount: Int)
}

pub fn start_charge() -> tazuna.OwnCommand(
  payments.Data,
  state.Event,
  PaymentRequest,
  Rejection,
) {
  tazuna.own_command(
    validates: [],
    decide: fn(ctx: tazuna.OwnCommandContext(payments.Data, PaymentRequest)) {
      let PaymentRequest(order:, amount:) = ctx.payload
      use <- tazuna.require(
        table.get(ctx.data.payments, order) == Error(Nil),
        or: AlreadyCharged,
      )
      use <- tazuna.require(amount > 0, or: AmountNotPositive)
      Ok([state.ChargeStarted(order:, amount:)])
    },
    ensures: [],
  )
}

pub fn start_refund() -> tazuna.OwnCommand(
  payments.Data,
  state.Event,
  tazuna.Id,
  Rejection,
) {
  tazuna.own_command(
    validates: [],
    decide: fn(ctx: tazuna.OwnCommandContext(payments.Data, tazuna.Id)) {
      use found <- table.lookup(
        ctx.data.payments,
        ctx.payload,
        or: NoSuchPayment,
      )
      case found.status {
        payments.Captured(transaction:) ->
          Ok([
            state.RefundStarted(
              order: ctx.payload,
              transaction:,
              amount: found.amount,
            ),
          ])
        _ -> Error(NotCaptured)
      }
    },
    ensures: [],
  )
}

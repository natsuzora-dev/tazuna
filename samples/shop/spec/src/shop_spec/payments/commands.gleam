//// Payments' commands, with the inputs they take and the rejections they give.

import shop_spec/caller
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

pub fn start_charge() -> tazuna.Command(
  payments.Records,
  state.Event,
  caller.Caller,
  PaymentRequest,
  Rejection,
  tazuna.Sendable,
) {
  tazuna.command(
    name: "start charge",
    callers: tazuna.own(),
    accepts: [],
    decide: fn(
      ctx: tazuna.CommandContext(
        payments.Records,
        caller.Caller,
        PaymentRequest,
      ),
    ) {
      let PaymentRequest(order:, amount:) = ctx.input
      use <- tazuna.require(
        table.get(ctx.records.payments, order) == Error(Nil),
        or: AlreadyCharged,
      )
      use <- tazuna.require(amount > 0, or: AmountNotPositive)
      Ok([state.ChargeStarted(order:, amount:)])
    },
    ensures: [],
  )
}

pub fn start_refund() -> tazuna.Command(
  payments.Records,
  state.Event,
  caller.Caller,
  tazuna.Id,
  Rejection,
  tazuna.Sendable,
) {
  tazuna.command(
    name: "start refund",
    callers: tazuna.own(),
    accepts: [],
    decide: fn(
      ctx: tazuna.CommandContext(payments.Records, caller.Caller, tazuna.Id),
    ) {
      use found <- table.lookup(
        ctx.records.payments,
        ctx.input,
        or: NoSuchPayment,
      )
      case found.status {
        payments.Captured(transaction:) ->
          Ok([
            state.RefundStarted(
              order: ctx.input,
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

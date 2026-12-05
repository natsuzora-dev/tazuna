//// Payments' commands, with the inputs they take and the rejections they give.

import shop_spec/caller.{type Caller}
import shop_spec/payments/state.{type Event, type Records}
import tazuna.{type Command, type CommandContext, type Id}
import tazuna/table

pub type Rejection {
  NoSuchPayment
  NotCaptured
  AlreadyCharged
  AmountNotPositive
}

pub type PaymentRequest {
  PaymentRequest(order: Id, amount: Int)
}

/// Starts the charge for an order, once. An amount that is not positive is
/// rejected, and no charge starts.
pub fn start_charge() -> Command(
  Records,
  Event,
  Caller,
  PaymentRequest,
  Rejection,
) {
  tazuna.command(
    name: "start charge",
    callers: [tazuna.Own],
    accepts: fn(_input) { [] },
    decide: fn(ctx: CommandContext(Records, Caller, PaymentRequest)) {
      let PaymentRequest(order:, amount:) = ctx.input
      use <- tazuna.require(
        table.get(ctx.records.payments, order) == Error(Nil),
        or: AlreadyCharged,
      )
      use <- tazuna.require(amount > 0, or: AmountNotPositive)
      Ok([state.ChargeStarted(order:, amount:)])
    },
    ensures: fn(_ctx: CommandContext(Records, Caller, PaymentRequest), _after) {
      []
    },
  )
}

/// Starts the refund of a captured charge.
pub fn start_refund() -> Command(Records, Event, Caller, Id, Rejection) {
  tazuna.command(
    name: "start refund",
    callers: [tazuna.Own],
    accepts: fn(_order) { [] },
    decide: fn(ctx: CommandContext(Records, Caller, Id)) {
      use found <- table.lookup(
        ctx.records.payments,
        ctx.input,
        or: NoSuchPayment,
      )
      case found.status {
        state.Captured(transaction:) ->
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
    ensures: fn(_ctx: CommandContext(Records, Caller, Id), _after) { [] },
  )
}

import gleam/option.{type Option, None, Some}
import shop_spec/caller.{type Caller, Staff}
import shop_spec/payments/state.{
  type Records, type Status, Captured, ChargeStarted, RefundStarted,
}
import tazuna.{type CommandContext, type Id, type QueryContext}
import tazuna/table

pub type Rejection {
  AlreadyCharged
  AmountNotPositive
  NothingToRefund
}

pub type Due {
  Due(order: Id, amount: Int)
}

/// Starts the charge for an order, once. Orders never asks for an amount that
/// is not positive; if it did, no outcome is published and the order's payment
/// deadline cancels it.
pub fn start_charge() -> tazuna.Command(
  Records,
  state.Event,
  Caller,
  Due,
  Rejection,
) {
  tazuna.command(
    name: "start charge",
    callers: [tazuna.Own],
    accepts: fn(_input) { [] },
    decide: fn(ctx: CommandContext(Records, Caller, Due)) {
      let Due(order, amount) = ctx.input
      use <- tazuna.require(
        table.get(ctx.records.payments, order) == None,
        or: AlreadyCharged,
      )
      use <- tazuna.require(amount > 0, or: AmountNotPositive)
      Ok([ChargeStarted(order, amount)])
    },
    ensures: fn(_ctx, _after) { [] },
  )
}

/// Starts the refund of a captured charge.
pub fn start_refund() -> tazuna.Command(
  Records,
  state.Event,
  Caller,
  Id,
  Rejection,
) {
  tazuna.command(
    name: "start refund",
    callers: [tazuna.Own],
    accepts: fn(_id) { [] },
    decide: fn(ctx: CommandContext(Records, Caller, Id)) {
      use payment <- table.lookup(
        ctx.records.payments,
        ctx.input,
        or: NothingToRefund,
      )
      case payment.status {
        Captured(transaction) -> Ok([RefundStarted(ctx.input, transaction)])
        _ -> Error(NothingToRefund)
      }
    },
    ensures: fn(_ctx, _after) { [] },
  )
}

pub fn payment_status() -> tazuna.Query(Records, Caller, Id, Option(Status)) {
  tazuna.query(
    name: "payment status",
    callers: [tazuna.Outside(Staff)],
    accepts: fn(_id) { [] },
    resolve: fn(ctx: QueryContext(Records, Caller, Id)) {
      case table.get(ctx.records.payments, ctx.input) {
        Some(payment) -> Some(payment.status)
        None -> None
      }
    },
  )
}

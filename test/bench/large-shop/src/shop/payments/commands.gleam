//// Payments' commands, with the inputs they take and the rejections they give.

import shop/caller
import shop/payments
import shop/payments/state
import tazuna
import tazuna/table

pub type Rejection {
  NoSuchPayment
  NotCaptured
  AlreadyCharged
  AmountNotPositive
  RefundTooLarge
  NotCharging
  NotDeclined
  OrderCancelled
  TooManyAttempts
  NotRefused
  UnknownTransaction
  NoSuchDispute
  DisputeAlreadyOpen
  DisputeNotOpen
}

pub type PaymentRequest {
  PaymentRequest(order: tazuna.Id, amount: Int)
}

pub type DisputeNotice {
  DisputeNotice(order: tazuna.Id, transaction: String)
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

/// Refunds what is left of a cancelled order's charge.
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
              amount: found.amount - found.refunded,
            ),
          ])
        _ -> Error(NotCaptured)
      }
    },
    ensures: [],
  )
}

/// Refunds part of a charge, as orders asks for a partial refund or a return.
pub fn start_partial_refund() -> tazuna.OwnCommand(
  payments.Data,
  state.Event,
  PaymentRequest,
  Rejection,
) {
  tazuna.own_command(
    validates: [],
    decide: fn(ctx: tazuna.OwnCommandContext(payments.Data, PaymentRequest)) {
      let PaymentRequest(order:, amount:) = ctx.payload
      use found <- table.lookup(ctx.data.payments, order, or: NoSuchPayment)
      use <- tazuna.require(amount > 0, or: AmountNotPositive)
      use <- tazuna.require(
        amount <= found.amount - found.refunded,
        or: RefundTooLarge,
      )
      case found.status {
        payments.Captured(transaction:) ->
          Ok([state.RefundStarted(order:, transaction:, amount:)])
        _ -> Error(NotCaptured)
      }
    },
    ensures: [],
  )
}

pub fn void_charge() -> tazuna.OwnCommand(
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
      use <- tazuna.require(found.status == payments.Charging, or: NotCharging)
      Ok([state.VoidStarted(order: ctx.payload)])
    },
    ensures: [],
  )
}

/// Records a dispute the gateway reported. The notice comes from outside, so
/// its transaction must be the one payments captured.
pub fn open_dispute() -> tazuna.OwnCommand(
  payments.Data,
  state.Event,
  DisputeNotice,
  Rejection,
) {
  tazuna.own_command(
    validates: [],
    decide: fn(ctx: tazuna.OwnCommandContext(payments.Data, DisputeNotice)) {
      let DisputeNotice(order:, transaction:) = ctx.payload
      use found <- table.lookup(ctx.data.payments, order, or: NoSuchPayment)
      use <- tazuna.require(
        table.get(ctx.data.disputes, order) == Error(Nil),
        or: DisputeAlreadyOpen,
      )
      use <- tazuna.require(
        found.status == payments.Captured(transaction:),
        or: UnknownTransaction,
      )
      Ok([state.DisputeRecorded(order:, transaction:)])
    },
    ensures: [],
  )
}

pub fn retry_payment() -> tazuna.Command(
  payments.Data,
  state.Event,
  caller.Caller,
  tazuna.Id,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Customer, []),
    validates: [],
    decide: fn(
      ctx: tazuna.CommandContext(payments.Data, caller.Caller, tazuna.Id),
    ) {
      use found <- table.lookup(
        ctx.data.payments,
        ctx.payload,
        or: NoSuchPayment,
      )
      use <- tazuna.require(found.status == payments.Declined, or: NotDeclined)
      use <- tazuna.require(!found.cancelled, or: OrderCancelled)
      use <- tazuna.require(
        found.attempt < state.max_attempts,
        or: TooManyAttempts,
      )
      Ok([state.ChargeRetried(order: ctx.payload, attempt: found.attempt + 1)])
    },
    ensures: [
      tazuna.rule(
        "a_retried_payment_is_charging",
        fn(after: tazuna.After(payments.Data, caller.Caller, tazuna.Id)) {
          case table.get(after.data.payments, after.ctx.payload) {
            Ok(found) -> found.status == payments.Charging
            Error(Nil) -> False
          }
        },
      ),
    ],
  )
}

pub fn retry_refund() -> tazuna.Command(
  payments.Data,
  state.Event,
  caller.Caller,
  tazuna.Id,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Staff, []),
    validates: [],
    decide: fn(
      ctx: tazuna.CommandContext(payments.Data, caller.Caller, tazuna.Id),
    ) {
      use found <- table.lookup(
        ctx.data.payments,
        ctx.payload,
        or: NoSuchPayment,
      )
      case found.status {
        payments.Refused(transaction:) ->
          Ok([
            state.RefundStarted(
              order: ctx.payload,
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
pub fn record_manual_refund() -> tazuna.Command(
  payments.Data,
  state.Event,
  caller.Caller,
  tazuna.Id,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Staff, []),
    validates: [],
    decide: fn(
      ctx: tazuna.CommandContext(payments.Data, caller.Caller, tazuna.Id),
    ) {
      use found <- table.lookup(
        ctx.data.payments,
        ctx.payload,
        or: NoSuchPayment,
      )
      case found.status {
        payments.Refused(..) ->
          Ok([state.ManualRefundRecorded(order: ctx.payload)])
        _ -> Error(NotRefused)
      }
    },
    ensures: [],
  )
}

fn open_dispute_of(
  data: payments.Data,
  order: tazuna.Id,
  then: fn(payments.Dispute) -> Result(List(state.Event), Rejection),
) -> Result(List(state.Event), Rejection) {
  use dispute <- table.lookup(data.disputes, order, or: NoSuchDispute)
  use <- tazuna.require(state.is_answerable(dispute.status), or: DisputeNotOpen)
  then(dispute)
}

pub fn contest_dispute() -> tazuna.Command(
  payments.Data,
  state.Event,
  caller.Caller,
  tazuna.Id,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Staff, []),
    validates: [],
    decide: fn(
      ctx: tazuna.CommandContext(payments.Data, caller.Caller, tazuna.Id),
    ) {
      use _dispute <- open_dispute_of(ctx.data, ctx.payload)
      Ok([state.EvidenceSubmitted(order: ctx.payload)])
    },
    ensures: [],
  )
}

pub fn concede_dispute() -> tazuna.Command(
  payments.Data,
  state.Event,
  caller.Caller,
  tazuna.Id,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Staff, []),
    validates: [],
    decide: fn(
      ctx: tazuna.CommandContext(payments.Data, caller.Caller, tazuna.Id),
    ) {
      use _dispute <- open_dispute_of(ctx.data, ctx.payload)
      Ok([state.DisputeConceded(order: ctx.payload)])
    },
    ensures: [],
  )
}

/// Concedes a dispute nobody answered in time.
pub fn expire_dispute() -> tazuna.OwnCommand(
  payments.Data,
  state.Event,
  tazuna.Id,
  Rejection,
) {
  tazuna.own_command(
    validates: [],
    decide: fn(ctx: tazuna.OwnCommandContext(payments.Data, tazuna.Id)) {
      use _dispute <- open_dispute_of(ctx.data, ctx.payload)
      Ok([state.DisputeConceded(order: ctx.payload)])
    },
    ensures: [],
  )
}

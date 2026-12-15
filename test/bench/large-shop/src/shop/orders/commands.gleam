//// Orders' commands from placing on: cancellations, returns, refunds,
//// coupons, and the own commands that move an order on as other services
//// report back. `checkout.gleam` holds the checkout's commands.

import shop/caller
import shop/orders
import shop/orders/state
import tazuna
import tazuna/instant
import tazuna/table

pub type Rejection {
  NoSuchOrder
  NoSuchProduct
  ProductNotListed
  OutOfStock
  NotADraft
  LineExists
  NoSuchLine
  NoSuchCoupon
  CouponExists
  CouponInactive
  CouponUsedUp
  CouponAlreadyApplied
  BelowCouponMinimum
  NoCoupon
  NoRate
  NoLines
  MissingShippingAddress
  MissingBillingAddress
  MissingShippingMethod
  TaxNotQuoted
  PricesChanged
  NothingToPay
  NotOpen
  NotCancellable
  NotAwaitingStock
  NotAwaitingPayment
  NotConfirmed
  NotShipped
  NotDelivered
  NotPaid
  AlreadyShipped
  ReturnWindowClosed
  NoSuchReturn
  ReturnNotOpen
  ReturnNotRequested
  ReturnNotAccepted
  RefundTooLarge
  UnknownRefund
}

pub type Cancellation {
  Cancellation(order: tazuna.Id, reason: orders.ShopReason)
}

pub type ReturnClaim {
  ReturnClaim(order: tazuna.Id, reason: orders.ReturnReason)
}

pub type NewCoupon {
  NewCoupon(code: String, amount_off: Int, min_subtotal: Int, uses: Int)
}

pub type Refund {
  Refund(order: tazuna.Id, amount: Int)
}

pub type Dispatch {
  Dispatch(order: tazuna.Id, tracking: String)
}

pub const max_coupon_uses: Int = 1000

fn order_of(
  data: orders.Data,
  order: tazuna.Id,
  then: fn(orders.Order) -> Result(List(state.Event), Rejection),
) -> Result(List(state.Event), Rejection) {
  use found <- table.lookup(data.orders, order, or: NoSuchOrder)
  then(found)
}

pub fn cancel_order() -> tazuna.Command(
  orders.Data,
  state.Event,
  caller.Caller,
  tazuna.Id,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Customer, []),
    validates: [],
    decide: fn(
      ctx: tazuna.CommandContext(orders.Data, caller.Caller, tazuna.Id),
    ) {
      use found <- order_of(ctx.data, ctx.payload)
      use <- tazuna.require(
        state.is_cancellable(found.status),
        or: NotCancellable,
      )
      Ok([state.OrderCancelled(order: ctx.payload, reason: orders.ByCustomer)])
    },
    ensures: [],
  )
}

pub fn request_return() -> tazuna.Command(
  orders.Data,
  state.Event,
  caller.Caller,
  ReturnClaim,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Customer, []),
    validates: [],
    decide: fn(
      ctx: tazuna.CommandContext(orders.Data, caller.Caller, ReturnClaim),
    ) {
      let ReturnClaim(order:, reason:) = ctx.payload
      use found <- order_of(ctx.data, order)
      use <- tazuna.require(found.status == orders.Delivered, or: NotDelivered)
      use <- tazuna.require(
        !instant.is_after(ctx.now, found.return_by),
        or: ReturnWindowClosed,
      )
      Ok([
        state.ReturnRequested(
          order:,
          reason:,
          amount: found.total - found.refunded,
        ),
      ])
    },
    ensures: [],
  )
}

fn open_return_of(
  data: orders.Data,
  order: tazuna.Id,
  then: fn(orders.ReturnRequest) -> Result(List(state.Event), Rejection),
) -> Result(List(state.Event), Rejection) {
  use found <- table.lookup(data.returns, order, or: NoSuchReturn)
  use <- tazuna.require(state.is_open_return(found.status), or: ReturnNotOpen)
  then(found)
}

pub fn withdraw_return() -> tazuna.Command(
  orders.Data,
  state.Event,
  caller.Caller,
  tazuna.Id,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Customer, []),
    validates: [],
    decide: fn(
      ctx: tazuna.CommandContext(orders.Data, caller.Caller, tazuna.Id),
    ) {
      use _found <- open_return_of(ctx.data, ctx.payload)
      Ok([state.ReturnWithdrawn(order: ctx.payload)])
    },
    ensures: [],
  )
}

pub fn create_coupon() -> tazuna.Command(
  orders.Data,
  state.Event,
  caller.Caller,
  NewCoupon,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Staff, []),
    validates: [
      tazuna.rule("code_is_not_empty", fn(payload: NewCoupon) {
        payload.code != ""
      }),
      tazuna.rule("amount_off_is_positive", fn(payload: NewCoupon) {
        payload.amount_off > 0
      }),
      tazuna.rule("minimum_is_not_negative", fn(payload: NewCoupon) {
        payload.min_subtotal >= 0
      }),
      tazuna.rule("uses_are_1_to_the_most_a_coupon_has", fn(payload: NewCoupon) {
        payload.uses >= 1 && payload.uses <= max_coupon_uses
      }),
    ],
    decide: fn(
      ctx: tazuna.CommandContext(orders.Data, caller.Caller, NewCoupon),
    ) {
      let p = ctx.payload
      use <- tazuna.require(
        table.get(ctx.data.coupons, p.code) == Error(Nil),
        or: CouponExists,
      )
      Ok([
        state.CouponCreated(
          code: p.code,
          coupon: orders.Coupon(
            amount_off: p.amount_off,
            min_subtotal: p.min_subtotal,
            uses_left: p.uses,
            active: True,
          ),
        ),
      ])
    },
    ensures: [],
  )
}

pub fn deactivate_coupon() -> tazuna.Command(
  orders.Data,
  state.Event,
  caller.Caller,
  String,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Staff, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(orders.Data, caller.Caller, String)) {
      use found <- table.lookup(ctx.data.coupons, ctx.payload, or: NoSuchCoupon)
      use <- tazuna.require(found.active, or: CouponInactive)
      Ok([state.CouponDeactivated(code: ctx.payload)])
    },
    ensures: [],
  )
}

pub fn staff_cancel_order() -> tazuna.Command(
  orders.Data,
  state.Event,
  caller.Caller,
  tazuna.Id,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Staff, []),
    validates: [],
    decide: fn(
      ctx: tazuna.CommandContext(orders.Data, caller.Caller, tazuna.Id),
    ) {
      use found <- order_of(ctx.data, ctx.payload)
      use <- tazuna.require(
        state.is_cancellable(found.status),
        or: NotCancellable,
      )
      Ok([
        state.OrderCancelled(
          order: ctx.payload,
          reason: orders.ByShop(reason: orders.StaffDecision),
        ),
      ])
    },
    ensures: [
      tazuna.rule(
        "the_order_is_cancelled",
        fn(after: tazuna.After(orders.Data, caller.Caller, tazuna.Id)) {
          case table.get(after.data.orders, after.ctx.payload) {
            Ok(found) -> !state.is_cancellable(found.status)
            Error(Nil) -> False
          }
        },
      ),
    ],
  )
}

pub fn accept_return() -> tazuna.Command(
  orders.Data,
  state.Event,
  caller.Caller,
  tazuna.Id,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Staff, []),
    validates: [],
    decide: fn(
      ctx: tazuna.CommandContext(orders.Data, caller.Caller, tazuna.Id),
    ) {
      use found <- open_return_of(ctx.data, ctx.payload)
      use <- tazuna.require(
        found.status == orders.Requested,
        or: ReturnNotRequested,
      )
      Ok([state.ReturnAccepted(order: ctx.payload)])
    },
    ensures: [],
  )
}

pub fn reject_return() -> tazuna.Command(
  orders.Data,
  state.Event,
  caller.Caller,
  tazuna.Id,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Staff, []),
    validates: [],
    decide: fn(
      ctx: tazuna.CommandContext(orders.Data, caller.Caller, tazuna.Id),
    ) {
      use found <- open_return_of(ctx.data, ctx.payload)
      use <- tazuna.require(
        found.status == orders.Requested,
        or: ReturnNotRequested,
      )
      Ok([state.ReturnRejected(order: ctx.payload)])
    },
    ensures: [],
  )
}

/// Staff refund part of a paid order, as a goodwill gesture or for a
/// missing item.
pub fn refund_order() -> tazuna.Command(
  orders.Data,
  state.Event,
  caller.Caller,
  Refund,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Staff, []),
    validates: [
      tazuna.rule("amount_is_positive", fn(payload: Refund) {
        payload.amount > 0
      }),
    ],
    decide: fn(ctx: tazuna.CommandContext(orders.Data, caller.Caller, Refund)) {
      let Refund(order:, amount:) = ctx.payload
      use found <- order_of(ctx.data, order)
      use <- tazuna.require(state.is_paid(found.status), or: NotPaid)
      use <- tazuna.require(
        amount <= found.total - found.refunded,
        or: RefundTooLarge,
      )
      Ok([state.RefundGranted(order:, amount:)])
    },
    ensures: [],
  )
}

pub fn resend_confirmation() -> tazuna.Command(
  orders.Data,
  state.Event,
  caller.Caller,
  tazuna.Id,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Staff, [caller.Customer]),
    validates: [],
    decide: fn(
      ctx: tazuna.CommandContext(orders.Data, caller.Caller, tazuna.Id),
    ) {
      use found <- order_of(ctx.data, ctx.payload)
      use <- tazuna.require(state.is_paid(found.status), or: NotConfirmed)
      Ok([state.ConfirmationResent(order: ctx.payload)])
    },
    ensures: [],
  )
}

pub fn request_payment() -> tazuna.OwnCommand(
  orders.Data,
  state.Event,
  tazuna.Id,
  Rejection,
) {
  tazuna.own_command(
    validates: [],
    decide: fn(ctx: tazuna.OwnCommandContext(orders.Data, tazuna.Id)) {
      use found <- order_of(ctx.data, ctx.payload)
      use <- tazuna.require(
        found.status == orders.AwaitingStock,
        or: NotAwaitingStock,
      )
      Ok([state.PaymentRequested(order: ctx.payload, amount: found.total)])
    },
    ensures: [],
  )
}

pub fn confirm_order() -> tazuna.OwnCommand(
  orders.Data,
  state.Event,
  tazuna.Id,
  Rejection,
) {
  tazuna.own_command(
    validates: [],
    decide: fn(ctx: tazuna.OwnCommandContext(orders.Data, tazuna.Id)) {
      use found <- order_of(ctx.data, ctx.payload)
      use <- tazuna.require(
        found.status == orders.AwaitingPayment,
        or: NotAwaitingPayment,
      )
      Ok([state.OrderConfirmed(order: ctx.payload)])
    },
    ensures: [],
  )
}

pub fn cancel_order_for_reason() -> tazuna.OwnCommand(
  orders.Data,
  state.Event,
  Cancellation,
  Rejection,
) {
  tazuna.own_command(
    validates: [],
    decide: fn(ctx: tazuna.OwnCommandContext(orders.Data, Cancellation)) {
      let order = ctx.payload.order
      use found <- order_of(ctx.data, order)
      use <- tazuna.require(state.is_open(found.status), or: NotOpen)
      Ok([
        state.OrderCancelled(
          order:,
          reason: orders.ByShop(reason: ctx.payload.reason),
        ),
      ])
    },
    ensures: [],
  )
}

pub fn mark_shipped() -> tazuna.OwnCommand(
  orders.Data,
  state.Event,
  Dispatch,
  Rejection,
) {
  tazuna.own_command(
    validates: [],
    decide: fn(ctx: tazuna.OwnCommandContext(orders.Data, Dispatch)) {
      let Dispatch(order:, tracking:) = ctx.payload
      use found <- order_of(ctx.data, order)
      use <- tazuna.require(found.status == orders.Confirmed, or: NotConfirmed)
      Ok([state.OrderShipped(order:, tracking:)])
    },
    ensures: [],
  )
}

pub fn mark_delivered() -> tazuna.OwnCommand(
  orders.Data,
  state.Event,
  tazuna.Id,
  Rejection,
) {
  tazuna.own_command(
    validates: [],
    decide: fn(ctx: tazuna.OwnCommandContext(orders.Data, tazuna.Id)) {
      use found <- order_of(ctx.data, ctx.payload)
      use <- tazuna.require(found.status == orders.Shipped, or: NotShipped)
      Ok([state.OrderDelivered(order: ctx.payload)])
    },
    ensures: [],
  )
}

/// Closes a delivered order once its return window passes.
pub fn close_order() -> tazuna.OwnCommand(
  orders.Data,
  state.Event,
  tazuna.Id,
  Rejection,
) {
  tazuna.own_command(
    validates: [],
    decide: fn(ctx: tazuna.OwnCommandContext(orders.Data, tazuna.Id)) {
      use found <- order_of(ctx.data, ctx.payload)
      use <- tazuna.require(found.status == orders.Delivered, or: NotDelivered)
      Ok([state.OrderClosed(order: ctx.payload)])
    },
    ensures: [],
  )
}

/// Takes back an accepted return the warehouse received, and refunds what
/// is left of the return's amount.
pub fn receive_return() -> tazuna.OwnCommand(
  orders.Data,
  state.Event,
  tazuna.Id,
  Rejection,
) {
  tazuna.own_command(
    validates: [],
    decide: fn(ctx: tazuna.OwnCommandContext(orders.Data, tazuna.Id)) {
      let order = ctx.payload
      use found <- order_of(ctx.data, order)
      use request <- table.lookup(ctx.data.returns, order, or: NoSuchReturn)
      use <- tazuna.require(
        request.status == orders.Accepted,
        or: ReturnNotAccepted,
      )
      let left = found.total - found.refunded
      let amount = case request.amount < left {
        True -> request.amount
        False -> left
      }
      case amount > 0 {
        True ->
          Ok([
            state.ReturnReceived(order:),
            state.RefundGranted(order:, amount:),
          ])
        False -> Ok([state.ReturnReceived(order:)])
      }
    },
    ensures: [],
  )
}

/// Ends an accepted return whose parcel did not come back in time.
pub fn expire_return() -> tazuna.OwnCommand(
  orders.Data,
  state.Event,
  tazuna.Id,
  Rejection,
) {
  tazuna.own_command(
    validates: [],
    decide: fn(ctx: tazuna.OwnCommandContext(orders.Data, tazuna.Id)) {
      use found <- table.lookup(ctx.data.returns, ctx.payload, or: NoSuchReturn)
      use <- tazuna.require(
        found.status == orders.Accepted,
        or: ReturnNotAccepted,
      )
      Ok([state.ReturnLapsed(order: ctx.payload)])
    },
    ensures: [],
  )
}

/// Takes back a refund the gateway refused, so staff can grant it again.
/// The amount comes from payments, so it is checked against what was
/// granted.
pub fn record_refund_failure() -> tazuna.OwnCommand(
  orders.Data,
  state.Event,
  Refund,
  Rejection,
) {
  tazuna.own_command(
    validates: [],
    decide: fn(ctx: tazuna.OwnCommandContext(orders.Data, Refund)) {
      let Refund(order:, amount:) = ctx.payload
      use found <- order_of(ctx.data, order)
      use <- tazuna.require(
        amount > 0 && amount <= found.refunded,
        or: UnknownRefund,
      )
      Ok([state.RefundReversed(order:, amount:)])
    },
    ensures: [],
  )
}

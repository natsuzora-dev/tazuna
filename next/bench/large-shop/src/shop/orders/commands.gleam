//// Orders' commands from placing on: cancellations, returns, refunds and
//// coupons. `checkout.gleam` holds the checkout's commands.

import shop/orders/state.{
  type Data, type Event, type ReturnReason, type ReturnRequest, ByCustomer,
  ByShop, ConfirmationResent, Coupon, CouponCreated, CouponDeactivated,
  Delivered, OrderCancelled, RefundGranted, Requested, ReturnAccepted,
  ReturnRejected, ReturnRequested, ReturnWithdrawn, StaffDecision,
  is_cancellable, is_open_return, is_paid, keep_order, time_to_ship_back,
}
import shop/shared.{type Caller, Customer, Staff, refuse}
import tazuna.{type Ask, type Change, type Id, type Input, type Rule, type Step}
import tazuna/instant
import tazuna/table

pub type Refusal {
  NoSuchOrder
  NoSuchCoupon
  CouponExists
  CouponInactive
  NotCancellable
  NotConfirmed
  NotDelivered
  NotPaid
  ReturnWindowClosed
  NoSuchReturn
  ReturnNotOpen
  ReturnNotRequested
  RefundTooLarge
}

pub type ReturnClaim {
  ReturnClaim(order: Id, reason: ReturnReason)
}

pub type NewCoupon {
  NewCoupon(code: String, amount_off: Int, min_subtotal: Int, uses: Int)
}

pub type Refund {
  Refund(order: Id, amount: Int)
}

pub const max_coupon_uses: Int = 1000

pub fn cancel_order() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Customer },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), _step) {
      use found <- table.lookup(data.orders, ask.what, or: NoSuchOrder)
      use <- refuse(unless: is_cancellable(found.status), with: NotCancellable)
      Ok([
        OrderCancelled(order: ask.what, email: found.email, reason: ByCustomer),
      ])
    },
    ensures: [],
  )
}

pub fn request_return() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Customer },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, ReturnClaim), step: Step) {
      let ReturnClaim(order:, reason:) = ask.what
      use found <- table.lookup(data.orders, order, or: NoSuchOrder)
      use <- refuse(unless: found.status == Delivered, with: NotDelivered)
      use <- refuse(
        unless: !instant.is_after(step.now, found.return_by),
        with: ReturnWindowClosed,
      )
      let amount = found.total - found.refunded
      Ok([ReturnRequested(order:, reason:, amount:, at: step.now)])
    },
    ensures: [],
  )
}

fn open_return_of(
  data: Data,
  order: Id,
  then: fn(ReturnRequest) -> Result(List(Event), Refusal),
) -> Result(List(Event), Refusal) {
  use found <- table.lookup(data.returns, order, or: NoSuchReturn)
  use <- refuse(unless: is_open_return(found.status), with: ReturnNotOpen)
  then(found)
}

pub fn withdraw_return() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Customer },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), step: Step) {
      use _found <- open_return_of(data, ask.what)
      Ok(keep_order(data, ask.what, ReturnWithdrawn(order: ask.what), step.now))
    },
    ensures: [],
  )
}

pub fn create_coupon() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [
      code_is_not_empty(),
      amount_off_is_positive(),
      minimum_is_not_negative(),
      uses_are_1_to_the_most_a_coupon_has(),
    ],
    events: fn(data: Data, ask: Ask(Caller, NewCoupon), _step) {
      let NewCoupon(code:, amount_off:, min_subtotal:, uses:) = ask.what
      use <- refuse(
        unless: table.get(data.coupons, code) == Error(Nil),
        with: CouponExists,
      )
      let coupon =
        Coupon(amount_off:, min_subtotal:, uses_left: uses, active: True)
      Ok([CouponCreated(code:, coupon:)])
    },
    ensures: [],
  )
}

fn code_is_not_empty() -> Rule(fn(NewCoupon) -> Bool) {
  tazuna.rule(fn(new: NewCoupon) { new.code != "" })
}

fn amount_off_is_positive() -> Rule(fn(NewCoupon) -> Bool) {
  tazuna.rule(fn(new: NewCoupon) { new.amount_off > 0 })
}

fn minimum_is_not_negative() -> Rule(fn(NewCoupon) -> Bool) {
  tazuna.rule(fn(new: NewCoupon) { new.min_subtotal >= 0 })
}

fn uses_are_1_to_the_most_a_coupon_has() -> Rule(fn(NewCoupon) -> Bool) {
  tazuna.rule(fn(new: NewCoupon) {
    new.uses >= 1 && new.uses <= max_coupon_uses
  })
}

pub fn deactivate_coupon() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, String), _step) {
      use found <- table.lookup(data.coupons, ask.what, or: NoSuchCoupon)
      use <- refuse(unless: found.active, with: CouponInactive)
      Ok([CouponDeactivated(code: ask.what)])
    },
    ensures: [],
  )
}

pub fn staff_cancel_order() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), _step) {
      use found <- table.lookup(data.orders, ask.what, or: NoSuchOrder)
      use <- refuse(unless: is_cancellable(found.status), with: NotCancellable)
      let reason = ByShop(reason: StaffDecision)
      Ok([OrderCancelled(order: ask.what, email: found.email, reason:)])
    },
    ensures: [the_order_is_cancelled()],
  )
}

fn the_order_is_cancelled() -> Rule(
  fn(Change(Data), Ask(Caller, Id), Step) -> Bool,
) {
  tazuna.rule(fn(data: Change(Data), ask: Ask(Caller, Id), _step) {
    case table.get(data.after.orders, ask.what) {
      Ok(found) -> !is_cancellable(found.status)
      Error(Nil) -> False
    }
  })
}

pub fn accept_return() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), step: Step) {
      use request <- open_return_of(data, ask.what)
      use <- refuse(
        unless: request.status == Requested,
        with: ReturnNotRequested,
      )
      use found <- table.lookup(data.orders, ask.what, or: NoSuchOrder)
      Ok([
        ReturnAccepted(
          order: ask.what,
          email: found.email,
          from: found.shipping_address,
          ship_back_by: instant.add(step.now, time_to_ship_back()),
        ),
      ])
    },
    ensures: [],
  )
}

pub fn reject_return() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), step: Step) {
      use request <- open_return_of(data, ask.what)
      use <- refuse(
        unless: request.status == Requested,
        with: ReturnNotRequested,
      )
      Ok(keep_order(data, ask.what, ReturnRejected(order: ask.what), step.now))
    },
    ensures: [],
  )
}

/// Staff refund part of a paid order, as a goodwill gesture or for a
/// missing item.
pub fn refund_order() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [amount_is_positive()],
    events: fn(data: Data, ask: Ask(Caller, Refund), _step) {
      let Refund(order:, amount:) = ask.what
      use found <- table.lookup(data.orders, order, or: NoSuchOrder)
      use <- refuse(unless: is_paid(found.status), with: NotPaid)
      use <- refuse(
        unless: amount <= found.total - found.refunded,
        with: RefundTooLarge,
      )
      Ok([RefundGranted(order:, amount:)])
    },
    ensures: [],
  )
}

fn amount_is_positive() -> Rule(fn(Refund) -> Bool) {
  tazuna.rule(fn(new: Refund) { new.amount > 0 })
}

pub fn resend_confirmation() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff || ask.who == Customer },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), _step) {
      use found <- table.lookup(data.orders, ask.what, or: NoSuchOrder)
      use <- refuse(unless: is_paid(found.status), with: NotConfirmed)
      Ok([ConfirmationResent(order: ask.what, email: found.email)])
    },
    ensures: [],
  )
}

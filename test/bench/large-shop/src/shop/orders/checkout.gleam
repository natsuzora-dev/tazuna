//// Orders' checkout commands: a customer fills a draft order, then places it.

import gleam/option
import shop/caller
import shop/orders
import shop/orders/commands
import shop/orders/state
import tazuna
import tazuna/bag
import tazuna/table

pub type LineChange {
  LineChange(order: tazuna.Id, sku: String, quantity: Int)
}

pub type LineRef {
  LineRef(order: tazuna.Id, sku: String)
}

pub type CouponUse {
  CouponUse(order: tazuna.Id, code: String)
}

pub type EmailChange {
  EmailChange(order: tazuna.Id, email: String)
}

pub type AddressChange {
  AddressChange(order: tazuna.Id, address: orders.Address)
}

pub type MethodChoice {
  MethodChoice(order: tazuna.Id, method: orders.ShippingMethod)
}

/// The app parses `email` as an address at its boundary and refuses a
/// request that does not parse, so the spec sees only parsed addresses.
pub fn start_checkout() -> tazuna.Command(
  orders.Data,
  state.Event,
  caller.Caller,
  String,
  commands.Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Customer, []),
    validates: [
      tazuna.rule("email_is_not_empty", fn(email: String) { email != "" }),
    ],
    decide: fn(ctx: tazuna.CommandContext(orders.Data, caller.Caller, String)) {
      Ok([
        state.CheckoutStarted(order: new_order(ctx.fresh), email: ctx.payload),
      ])
    },
    ensures: [
      tazuna.rule(
        "a_new_checkout_is_an_empty_draft",
        fn(after: tazuna.After(orders.Data, caller.Caller, String)) {
          case table.get(after.data.orders, new_order(after.ctx.fresh)) {
            Ok(found) ->
              found.status == orders.Draft && bag.size(found.lines) == 0
            Error(Nil) -> False
          }
        },
      ),
    ],
  )
}

/// The order a run of `start_checkout` makes, from its source of new ids.
pub fn new_order(fresh: tazuna.Fresh) -> tazuna.Id {
  tazuna.fresh(fresh, "order")
}

fn draft_of(
  data: orders.Data,
  order: tazuna.Id,
  then: fn(orders.Order) -> Result(List(state.Event), commands.Rejection),
) -> Result(List(state.Event), commands.Rejection) {
  use found <- table.lookup(data.orders, order, or: commands.NoSuchOrder)
  use <- tazuna.require(found.status == orders.Draft, or: commands.NotADraft)
  then(found)
}

fn has_line(found: orders.Order, sku: String) -> Bool {
  bag.any(found.lines, satisfying: fn(line) { line.sku == sku })
}

fn address_is_complete(address: orders.Address) -> Bool {
  address.name != "" && address.street != "" && address.city != ""
}

pub fn add_line() -> tazuna.Command(
  orders.Data,
  state.Event,
  caller.Caller,
  LineChange,
  commands.Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Customer, []),
    validates: [
      tazuna.rule("sku_is_not_empty", fn(payload: LineChange) {
        payload.sku != ""
      }),
      tazuna.rule("quantity_is_1_to_10", fn(payload: LineChange) {
        payload.quantity >= 1 && payload.quantity <= state.max_quantity
      }),
    ],
    decide: fn(
      ctx: tazuna.CommandContext(orders.Data, caller.Caller, LineChange),
    ) {
      let LineChange(order:, sku:, quantity:) = ctx.payload
      use found <- draft_of(ctx.data, order)
      use listing <- table.lookup(
        ctx.data.listings,
        sku,
        or: commands.NoSuchProduct,
      )
      use <- tazuna.require(listing.listed, or: commands.ProductNotListed)
      use <- tazuna.require(listing.in_stock, or: commands.OutOfStock)
      use <- tazuna.require(!has_line(found, sku), or: commands.LineExists)
      Ok([
        state.LineAdded(
          order:,
          line: orders.Line(sku:, quantity:, unit_price: listing.price),
        ),
      ])
    },
    ensures: [],
  )
}

pub fn remove_line() -> tazuna.Command(
  orders.Data,
  state.Event,
  caller.Caller,
  LineRef,
  commands.Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Customer, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(orders.Data, caller.Caller, LineRef)) {
      let LineRef(order:, sku:) = ctx.payload
      use found <- draft_of(ctx.data, order)
      use <- tazuna.require(has_line(found, sku), or: commands.NoSuchLine)
      Ok([state.LineRemoved(order:, sku:)])
    },
    ensures: [],
  )
}

pub fn change_quantity() -> tazuna.Command(
  orders.Data,
  state.Event,
  caller.Caller,
  LineChange,
  commands.Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Customer, []),
    validates: [
      tazuna.rule("quantity_is_1_to_10", fn(payload: LineChange) {
        payload.quantity >= 1 && payload.quantity <= state.max_quantity
      }),
    ],
    decide: fn(
      ctx: tazuna.CommandContext(orders.Data, caller.Caller, LineChange),
    ) {
      let LineChange(order:, sku:, quantity:) = ctx.payload
      use found <- draft_of(ctx.data, order)
      use <- tazuna.require(has_line(found, sku), or: commands.NoSuchLine)
      Ok([state.QuantityChanged(order:, sku:, quantity:)])
    },
    ensures: [],
  )
}

pub fn apply_coupon() -> tazuna.Command(
  orders.Data,
  state.Event,
  caller.Caller,
  CouponUse,
  commands.Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Customer, []),
    validates: [
      tazuna.rule("code_is_not_empty", fn(payload: CouponUse) {
        payload.code != ""
      }),
    ],
    decide: fn(
      ctx: tazuna.CommandContext(orders.Data, caller.Caller, CouponUse),
    ) {
      let CouponUse(order:, code:) = ctx.payload
      use found <- draft_of(ctx.data, order)
      use <- tazuna.require(
        found.coupon == option.None,
        or: commands.CouponAlreadyApplied,
      )
      use coupon <- table.lookup(
        ctx.data.coupons,
        code,
        or: commands.NoSuchCoupon,
      )
      use <- tazuna.require(coupon.active, or: commands.CouponInactive)
      use <- tazuna.require(coupon.uses_left > 0, or: commands.CouponUsedUp)
      use <- tazuna.require(
        found.subtotal >= coupon.min_subtotal,
        or: commands.BelowCouponMinimum,
      )
      Ok([
        state.CouponApplied(
          order:,
          coupon: orders.AppliedCoupon(code:, amount_off: coupon.amount_off),
        ),
      ])
    },
    ensures: [],
  )
}

pub fn remove_coupon() -> tazuna.Command(
  orders.Data,
  state.Event,
  caller.Caller,
  tazuna.Id,
  commands.Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Customer, []),
    validates: [],
    decide: fn(
      ctx: tazuna.CommandContext(orders.Data, caller.Caller, tazuna.Id),
    ) {
      use found <- draft_of(ctx.data, ctx.payload)
      use <- tazuna.require(found.coupon != option.None, or: commands.NoCoupon)
      Ok([state.CouponRemoved(order: ctx.payload)])
    },
    ensures: [],
  )
}

/// A customer may correct their email until the order is shipped.
pub fn set_email() -> tazuna.Command(
  orders.Data,
  state.Event,
  caller.Caller,
  EmailChange,
  commands.Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Customer, []),
    validates: [
      tazuna.rule("email_is_not_empty", fn(payload: EmailChange) {
        payload.email != ""
      }),
    ],
    decide: fn(
      ctx: tazuna.CommandContext(orders.Data, caller.Caller, EmailChange),
    ) {
      let EmailChange(order:, email:) = ctx.payload
      use found <- table.lookup(
        ctx.data.orders,
        order,
        or: commands.NoSuchOrder,
      )
      use <- tazuna.require(
        found.status == orders.Draft || state.is_cancellable(found.status),
        or: commands.AlreadyShipped,
      )
      Ok([state.EmailChanged(order:, email:)])
    },
    ensures: [],
  )
}

pub fn set_shipping_address() -> tazuna.Command(
  orders.Data,
  state.Event,
  caller.Caller,
  AddressChange,
  commands.Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Customer, []),
    validates: [
      tazuna.rule("address_is_complete", fn(payload: AddressChange) {
        address_is_complete(payload.address)
      }),
    ],
    decide: fn(
      ctx: tazuna.CommandContext(orders.Data, caller.Caller, AddressChange),
    ) {
      let AddressChange(order:, address:) = ctx.payload
      use _found <- draft_of(ctx.data, order)
      Ok([state.ShippingAddressSet(order:, address:)])
    },
    ensures: [],
  )
}

pub fn set_billing_address() -> tazuna.Command(
  orders.Data,
  state.Event,
  caller.Caller,
  AddressChange,
  commands.Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Customer, []),
    validates: [
      tazuna.rule("address_is_complete", fn(payload: AddressChange) {
        address_is_complete(payload.address)
      }),
    ],
    decide: fn(
      ctx: tazuna.CommandContext(orders.Data, caller.Caller, AddressChange),
    ) {
      let AddressChange(order:, address:) = ctx.payload
      use _found <- draft_of(ctx.data, order)
      Ok([state.BillingAddressSet(order:, address:)])
    },
    ensures: [],
  )
}

pub fn choose_shipping_method() -> tazuna.Command(
  orders.Data,
  state.Event,
  caller.Caller,
  MethodChoice,
  commands.Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Customer, []),
    validates: [],
    decide: fn(
      ctx: tazuna.CommandContext(orders.Data, caller.Caller, MethodChoice),
    ) {
      let MethodChoice(order:, method:) = ctx.payload
      use _found <- draft_of(ctx.data, order)
      use fee <- table.lookup(ctx.data.rates, method, or: commands.NoRate)
      Ok([state.ShippingMethodChosen(order:, method:, fee:)])
    },
    ensures: [],
  )
}

pub fn abandon_checkout() -> tazuna.Command(
  orders.Data,
  state.Event,
  caller.Caller,
  tazuna.Id,
  commands.Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Customer, []),
    validates: [],
    decide: fn(
      ctx: tazuna.CommandContext(orders.Data, caller.Caller, tazuna.Id),
    ) {
      use _found <- draft_of(ctx.data, ctx.payload)
      Ok([state.CheckoutAbandoned(order: ctx.payload)])
    },
    ensures: [],
  )
}

/// Places a draft that is ready: it has lines at the prices the catalog
/// still lists, both addresses, a shipping method, a tax quote for the
/// checkout as it stands, a coupon that is still usable, and money to pay.
pub fn place_order() -> tazuna.Command(
  orders.Data,
  state.Event,
  caller.Caller,
  tazuna.Id,
  commands.Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Customer, []),
    validates: [],
    decide: fn(
      ctx: tazuna.CommandContext(orders.Data, caller.Caller, tazuna.Id),
    ) {
      let order = ctx.payload
      use found <- draft_of(ctx.data, order)
      use <- tazuna.require(bag.size(found.lines) >= 1, or: commands.NoLines)
      use <- tazuna.require(
        found.shipping_address != option.None,
        or: commands.MissingShippingAddress,
      )
      use <- tazuna.require(
        found.billing_address != option.None,
        or: commands.MissingBillingAddress,
      )
      use <- tazuna.require(
        found.shipping_method != option.None,
        or: commands.MissingShippingMethod,
      )
      use <- tazuna.require(found.tax != option.None, or: commands.TaxNotQuoted)
      use <- tazuna.require(
        bag.all(found.lines, satisfying: fn(line) {
          case table.get(ctx.data.listings, line.sku) {
            Ok(listing) ->
              listing.listed
              && listing.in_stock
              && listing.price == line.unit_price
            Error(Nil) -> False
          }
        }),
        or: commands.PricesChanged,
      )
      use <- tazuna.require(
        coupon_still_usable(ctx.data, found.coupon),
        or: commands.CouponUsedUp,
      )
      use <- tazuna.require(found.total > 0, or: commands.NothingToPay)
      Ok([
        state.OrderPlaced(
          order:,
          email: found.email,
          lines: found.lines,
          total: found.total,
        ),
      ])
    },
    ensures: [
      tazuna.rule(
        "the_placed_order_waits_for_stock",
        fn(after: tazuna.After(orders.Data, caller.Caller, tazuna.Id)) {
          case table.get(after.data.orders, after.ctx.payload) {
            Ok(found) -> found.status == orders.AwaitingStock
            Error(Nil) -> False
          }
        },
      ),
    ],
  )
}

fn coupon_still_usable(
  data: orders.Data,
  coupon: option.Option(orders.AppliedCoupon),
) -> Bool {
  case coupon {
    option.Some(applied) ->
      case table.get(data.coupons, applied.code) {
        Ok(found) -> found.active && found.uses_left > 0
        Error(Nil) -> False
      }
    option.None -> True
  }
}

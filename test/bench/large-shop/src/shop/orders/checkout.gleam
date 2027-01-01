//// Orders' checkout commands: a customer fills a draft order, then places it.

import gleam/option.{type Option, None, Some}
import shop/orders/state.{
  type AppliedCoupon, type Data, type Event, type Order, AppliedCoupon,
  AwaitingStock, BillingAddressSet, CheckoutAbandoned, CheckoutStarted,
  CouponApplied, CouponRemoved, Draft, EmailChanged, LineAdded, LineRemoved,
  Order, OrderPlaced, QuantityChanged, ShippingAddressSet, ShippingMethodChosen,
  TaxAsked, is_cancellable, max_quantity, time_to_pay,
}
import shop/shared.{
  type Address, type Caller, type ShippingMethod, Customer, Line, is_complete,
  refuse,
}
import tazuna.{type Ask, type Change, type Id, type Input, type Rule, type Step}
import tazuna/bag
import tazuna/instant
import tazuna/table

pub type Refusal {
  NoSuchOrder
  NoSuchProduct
  ProductNotListed
  OutOfStock
  NotADraft
  LineExists
  NoSuchLine
  NoSuchCoupon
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
  AlreadyShipped
}

pub type LineChange {
  LineChange(order: Id, sku: String, quantity: Int)
}

pub type LineRef {
  LineRef(order: Id, sku: String)
}

pub type CouponUse {
  CouponUse(order: Id, code: String)
}

pub type EmailChange {
  EmailChange(order: Id, email: String)
}

pub type AddressChange {
  AddressChange(order: Id, address: Address)
}

pub type MethodChoice {
  MethodChoice(order: Id, method: ShippingMethod)
}

/// The app parses `email` as an address at its boundary and refuses a
/// request that does not parse, so the spec sees only parsed addresses.
pub fn start_checkout() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Customer },
    requires: [email_is_not_empty()],
    events: fn(_data: Data, ask: Ask(Caller, String), step: Step) -> Result(
      List(Event),
      Refusal,
    ) {
      Ok([
        CheckoutStarted(
          order: tazuna.new_id(step, "order"),
          email: ask.what,
          at: step.now,
        ),
      ])
    },
    ensures: [a_new_checkout_is_an_empty_draft()],
  )
}

fn email_is_not_empty() -> Rule(fn(String) -> Bool) {
  tazuna.rule(fn(email: String) { email != "" })
}

fn a_new_checkout_is_an_empty_draft() -> Rule(
  fn(Change(Data), Ask(Caller, String), Step) -> Bool,
) {
  tazuna.rule(fn(data: Change(Data), _ask: Ask(Caller, String), step: Step) {
    case table.get(data.after.orders, tazuna.new_id(step, "order")) {
      Ok(found) -> found.status == Draft && bag.size(found.lines) == 0
      Error(Nil) -> False
    }
  })
}

fn draft_of(
  data: Data,
  order: Id,
  then: fn(Order) -> Result(List(Event), Refusal),
) -> Result(List(Event), Refusal) {
  use found <- table.lookup(data.orders, order, or: NoSuchOrder)
  use <- refuse(unless: found.status == Draft, with: NotADraft)
  then(found)
}

fn has_line(found: Order, sku: String) -> Bool {
  bag.any(found.lines, satisfying: fn(line) { line.sku == sku })
}

/// The event, and the question for the tax on the checkout as it leaves it,
/// once the checkout has a shipping address.
fn repriced(data: Data, order: Id, event: Event) -> List(Event) {
  case table.get(state.apply(data, event).orders, order) {
    Ok(Order(shipping_address: Some(address), ..) as found) -> [
      event,
      TaxAsked(
        order:,
        country: address.country,
        goods: found.subtotal - found.discount,
        shipping: found.shipping_fee,
      ),
    ]
    _ -> [event]
  }
}

pub fn add_line() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Customer },
    requires: [sku_is_not_empty(), quantity_is_1_to_10()],
    events: fn(data: Data, ask: Ask(Caller, LineChange), _step) {
      let LineChange(order:, sku:, quantity:) = ask.what
      use found <- draft_of(data, order)
      use listing <- table.lookup(data.listings, sku, or: NoSuchProduct)
      use <- refuse(unless: listing.listed, with: ProductNotListed)
      use <- refuse(unless: listing.in_stock, with: OutOfStock)
      use <- refuse(unless: !has_line(found, sku), with: LineExists)
      let line = Line(sku:, quantity:, unit_price: listing.price)
      Ok(repriced(data, order, LineAdded(order:, line:)))
    },
    ensures: [],
  )
}

fn sku_is_not_empty() -> Rule(fn(LineChange) -> Bool) {
  tazuna.rule(fn(new: LineChange) { new.sku != "" })
}

fn quantity_is_1_to_10() -> Rule(fn(LineChange) -> Bool) {
  tazuna.rule(fn(new: LineChange) {
    new.quantity >= 1 && new.quantity <= max_quantity
  })
}

pub fn remove_line() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Customer },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, LineRef), _step) {
      let LineRef(order:, sku:) = ask.what
      use found <- draft_of(data, order)
      use <- refuse(unless: has_line(found, sku), with: NoSuchLine)
      Ok(repriced(data, order, LineRemoved(order:, sku:)))
    },
    ensures: [],
  )
}

pub fn change_quantity() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Customer },
    requires: [quantity_is_1_to_10()],
    events: fn(data: Data, ask: Ask(Caller, LineChange), _step) {
      let LineChange(order:, sku:, quantity:) = ask.what
      use found <- draft_of(data, order)
      use <- refuse(unless: has_line(found, sku), with: NoSuchLine)
      Ok(repriced(data, order, QuantityChanged(order:, sku:, quantity:)))
    },
    ensures: [],
  )
}

pub fn apply_coupon() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Customer },
    requires: [code_is_not_empty()],
    events: fn(data: Data, ask: Ask(Caller, CouponUse), _step) {
      let CouponUse(order:, code:) = ask.what
      use found <- draft_of(data, order)
      use <- refuse(unless: found.coupon == None, with: CouponAlreadyApplied)
      use coupon <- table.lookup(data.coupons, code, or: NoSuchCoupon)
      use <- refuse(unless: coupon.active, with: CouponInactive)
      use <- refuse(unless: coupon.uses_left > 0, with: CouponUsedUp)
      use <- refuse(
        unless: found.subtotal >= coupon.min_subtotal,
        with: BelowCouponMinimum,
      )
      let applied = AppliedCoupon(code:, amount_off: coupon.amount_off)
      Ok(repriced(data, order, CouponApplied(order:, coupon: applied)))
    },
    ensures: [],
  )
}

fn code_is_not_empty() -> Rule(fn(CouponUse) -> Bool) {
  tazuna.rule(fn(new: CouponUse) { new.code != "" })
}

pub fn remove_coupon() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Customer },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), _step) {
      use found <- draft_of(data, ask.what)
      use <- refuse(unless: found.coupon != None, with: NoCoupon)
      Ok(repriced(data, ask.what, CouponRemoved(order: ask.what)))
    },
    ensures: [],
  )
}

/// A customer may correct their email until the order is shipped.
pub fn set_email() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Customer },
    requires: [new_email_is_not_empty()],
    events: fn(data: Data, ask: Ask(Caller, EmailChange), _step) {
      let EmailChange(order:, email:) = ask.what
      use found <- table.lookup(data.orders, order, or: NoSuchOrder)
      use <- refuse(
        unless: found.status == Draft || is_cancellable(found.status),
        with: AlreadyShipped,
      )
      Ok([EmailChanged(order:, email:)])
    },
    ensures: [],
  )
}

fn new_email_is_not_empty() -> Rule(fn(EmailChange) -> Bool) {
  tazuna.rule(fn(new: EmailChange) { new.email != "" })
}

pub fn set_shipping_address() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Customer },
    requires: [address_is_complete()],
    events: fn(data: Data, ask: Ask(Caller, AddressChange), _step) {
      let AddressChange(order:, address:) = ask.what
      use _found <- draft_of(data, order)
      Ok(repriced(data, order, ShippingAddressSet(order:, address:)))
    },
    ensures: [],
  )
}

fn address_is_complete() -> Rule(fn(AddressChange) -> Bool) {
  tazuna.rule(fn(new: AddressChange) { is_complete(new.address) })
}

pub fn set_billing_address() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Customer },
    requires: [address_is_complete()],
    events: fn(data: Data, ask: Ask(Caller, AddressChange), _step) {
      let AddressChange(order:, address:) = ask.what
      use _found <- draft_of(data, order)
      Ok([BillingAddressSet(order:, address:)])
    },
    ensures: [],
  )
}

pub fn choose_shipping_method() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Customer },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, MethodChoice), _step) {
      let MethodChoice(order:, method:) = ask.what
      use _found <- draft_of(data, order)
      use fee <- table.lookup(data.rates, method, or: NoRate)
      Ok(repriced(data, order, ShippingMethodChosen(order:, method:, fee:)))
    },
    ensures: [],
  )
}

pub fn abandon_checkout() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Customer },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), _step) {
      use _found <- draft_of(data, ask.what)
      Ok([CheckoutAbandoned(order: ask.what)])
    },
    ensures: [],
  )
}

/// Places a draft that is ready: it has lines at the prices the catalog
/// still lists, both addresses, a shipping method, a tax quote for the
/// checkout as it stands, a coupon that is still usable, and money to pay.
pub fn place_order() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Customer },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), step: Step) {
      let order = ask.what
      use found <- draft_of(data, order)
      use <- refuse(unless: bag.size(found.lines) >= 1, with: NoLines)
      use <- refuse(
        unless: found.shipping_address != None,
        with: MissingShippingAddress,
      )
      use <- refuse(
        unless: found.billing_address != None,
        with: MissingBillingAddress,
      )
      use <- refuse(
        unless: found.shipping_method != None,
        with: MissingShippingMethod,
      )
      use <- refuse(unless: found.tax != None, with: TaxNotQuoted)
      use <- refuse(
        unless: bag.all(found.lines, satisfying: fn(line) {
          case table.get(data.listings, line.sku) {
            Ok(listing) ->
              listing.listed
              && listing.in_stock
              && listing.price == line.unit_price
            Error(Nil) -> False
          }
        }),
        with: PricesChanged,
      )
      use <- refuse(
        unless: is_still_usable(data, found.coupon),
        with: CouponUsedUp,
      )
      use <- refuse(unless: found.total > 0, with: NothingToPay)
      Ok([
        OrderPlaced(
          order:,
          email: found.email,
          lines: found.lines,
          total: found.total,
          pay_by: instant.add(step.now, time_to_pay()),
        ),
      ])
    },
    ensures: [the_placed_order_waits_for_stock()],
  )
}

fn is_still_usable(data: Data, coupon: Option(AppliedCoupon)) -> Bool {
  case coupon {
    Some(applied) ->
      case table.get(data.coupons, applied.code) {
        Ok(found) -> found.active && found.uses_left > 0
        Error(Nil) -> False
      }
    None -> True
  }
}

fn the_placed_order_waits_for_stock() -> Rule(
  fn(Change(Data), Ask(Caller, Id), Step) -> Bool,
) {
  tazuna.rule(fn(data: Change(Data), ask: Ask(Caller, Id), _step) {
    case table.get(data.after.orders, ask.what) {
      Ok(found) -> found.status == AwaitingStock
      Error(Nil) -> False
    }
  })
}

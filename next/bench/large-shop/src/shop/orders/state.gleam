//// Orders' data, the events that write them, and the rules they keep.

import gleam/option.{type Option, None, Some}
import shop/shared.{
  type Address, type Country, type Line, type ShippingMethod, Line, max_fee,
}
import tazuna.{type Id, type OwnPast, type Rule}
import tazuna/bag.{type Bag}
import tazuna/duration.{type Duration}
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

pub type Status {
  /// The customer is still checking out.
  Draft
  AwaitingStock
  AwaitingPayment
  Confirmed
  Shipped
  Delivered
  ReturnOpen
  Returned
  /// Delivered, and the return window has closed.
  Closed
  Cancelled(reason: Reason)
}

pub type Reason {
  ByCustomer
  ByShop(reason: ShopReason)
}

pub type ShopReason {
  NoStock
  PaymentDeclined
  NotPaidInTime
  StaffDecision
}

/// A coupon on a checkout, with the cents it takes off.
pub type AppliedCoupon {
  AppliedCoupon(code: String, amount_off: Int)
}

/// An order from its checkout on. `subtotal` is the sum of its lines,
/// `discount` what its coupon takes off it, and `total` what the customer
/// pays with shipping and tax. `tax` is None until the tax service quotes
/// the checkout as it stands. `refunded` counts the refunds granted.
pub type Order {
  Order(
    email: String,
    lines: Bag(Line),
    coupon: Option(AppliedCoupon),
    shipping_address: Option(Address),
    billing_address: Option(Address),
    shipping_method: Option(ShippingMethod),
    shipping_fee: Int,
    tax: Option(Int),
    subtotal: Int,
    discount: Int,
    total: Int,
    refunded: Int,
    status: Status,
    pay_by: Instant,
    return_by: Instant,
  )
}

/// A coupon staff created: the cents it takes off a checkout of at least
/// `min_subtotal`, and how many more orders may use it.
pub type Coupon {
  Coupon(amount_off: Int, min_subtotal: Int, uses_left: Int, active: Bool)
}

pub type ReturnReason {
  Damaged
  WrongItem
  ChangedMind
}

pub type ReturnStatus {
  Requested
  Accepted
  Rejected
  Received
  Withdrawn
  Lapsed
}

/// A customer's request to return a delivered order for `amount` cents,
/// which must reach the warehouse by `ship_back_by` once accepted.
pub type ReturnRequest {
  ReturnRequest(
    reason: ReturnReason,
    status: ReturnStatus,
    amount: Int,
    requested_at: Instant,
    ship_back_by: Instant,
  )
}

/// What orders knows of a product from the catalog and inventory.
pub type Listing {
  Listing(price: Int, listed: Bool, in_stock: Bool)
}

/// Orders by id, what orders knows of each product by SKU, coupons by code,
/// the latest return of each order by the order's id, and the fee of each
/// shipping method in cents.
pub type Data {
  Data(
    orders: Table(Id, Order),
    listings: Table(String, Listing),
    coupons: Table(String, Coupon),
    returns: Table(Id, ReturnRequest),
    rates: Table(ShippingMethod, Int),
  )
}

pub type Event {
  CheckoutStarted(order: Id, email: String, at: Instant)
  LineAdded(order: Id, line: Line)
  LineRemoved(order: Id, sku: String)
  QuantityChanged(order: Id, sku: String, quantity: Int)
  CouponApplied(order: Id, coupon: AppliedCoupon)
  CouponRemoved(order: Id)
  EmailChanged(order: Id, email: String)
  ShippingAddressSet(order: Id, address: Address)
  BillingAddressSet(order: Id, address: Address)
  ShippingMethodChosen(order: Id, method: ShippingMethod, fee: Int)
  /// What the checkout pays tax on has changed.
  TaxAsked(order: Id, country: Country, goods: Int, shipping: Int)
  /// The tax service's quote for a checkout of these goods and shipping.
  TaxQuoted(order: Id, goods: Int, shipping: Int, tax: Int)
  CheckoutAbandoned(order: Id)
  OrderPlaced(
    order: Id,
    email: String,
    lines: Bag(Line),
    total: Int,
    pay_by: Instant,
  )
  PaymentRequested(order: Id, amount: Int)
  OrderConfirmed(
    order: Id,
    email: String,
    address: Option(Address),
    method: Option(ShippingMethod),
    lines: Bag(Line),
  )
  OrderCancelled(order: Id, email: String, reason: Reason)
  OrderShipped(order: Id, email: String, tracking: String)
  OrderDelivered(order: Id, email: String, return_by: Instant)
  OrderClosed(order: Id)
  ReturnRequested(order: Id, reason: ReturnReason, amount: Int, at: Instant)
  ReturnWithdrawn(order: Id)
  ReturnAccepted(
    order: Id,
    email: String,
    from: Option(Address),
    ship_back_by: Instant,
  )
  ReturnRejected(order: Id)
  ReturnLapsed(order: Id)
  ReturnReceived(order: Id)
  RefundGranted(order: Id, amount: Int)
  RefundReversed(order: Id, amount: Int)
  RefundSent(order: Id, email: String, amount: Int)
  ConfirmationResent(order: Id, email: String)
  CouponCreated(code: String, coupon: Coupon)
  CouponDeactivated(code: String)
  PriceHeard(sku: String, price: Int)
  ProductListed(sku: String, price: Int)
  ProductDelisted(sku: String)
  AvailabilityHeard(sku: String, in_stock: Bool)
  RateHeard(method: ShippingMethod, fee: Int)
}

pub const max_quantity: Int = 10

pub fn time_to_pay() -> Duration {
  duration.minutes(15)
}

pub fn time_to_return() -> Duration {
  duration.hours(720)
}

pub fn time_to_ship_back() -> Duration {
  duration.hours(336)
}

pub fn lateness_bound() -> Duration {
  duration.minutes(1)
}

pub fn apply(data: Data, event: Event) -> Data {
  case event {
    CheckoutStarted(order:, email:, at:) -> {
      let new =
        Order(
          email:,
          lines: bag.from_list([]),
          coupon: None,
          shipping_address: None,
          billing_address: None,
          shipping_method: None,
          shipping_fee: 0,
          tax: None,
          subtotal: 0,
          discount: 0,
          total: 0,
          refunded: 0,
          status: Draft,
          pay_by: at,
          return_by: at,
        )
      Data(..data, orders: table.insert(data.orders, order, new))
    }
    LineAdded(order:, line:) ->
      reprice(data, order, fn(found) {
        Order(..found, lines: bag.insert(found.lines, line))
      })
    LineRemoved(order:, sku:) ->
      reprice(data, order, fn(found) {
        Order(
          ..found,
          lines: bag.filter(found.lines, keeping: fn(line) { line.sku != sku }),
        )
      })
    QuantityChanged(order:, sku:, quantity:) ->
      reprice(data, order, fn(found) {
        Order(
          ..found,
          lines: bag.map(found.lines, with: fn(line) {
            case line.sku == sku {
              True -> Line(..line, quantity:)
              False -> line
            }
          }),
        )
      })
    CouponApplied(order:, coupon:) ->
      reprice(data, order, fn(found) { Order(..found, coupon: Some(coupon)) })
    CouponRemoved(order:) ->
      reprice(data, order, fn(found) { Order(..found, coupon: None) })
    EmailChanged(order:, email:) ->
      update(data, order, fn(found) { Order(..found, email:) })
    ShippingAddressSet(order:, address:) ->
      reprice(data, order, fn(found) {
        Order(..found, shipping_address: Some(address))
      })
    BillingAddressSet(order:, address:) ->
      update(data, order, fn(found) {
        Order(..found, billing_address: Some(address))
      })
    ShippingMethodChosen(order:, method:, fee:) ->
      reprice(data, order, fn(found) {
        Order(..found, shipping_method: Some(method), shipping_fee: fee)
      })
    TaxQuoted(order:, goods:, shipping:, tax:) ->
      update(data, order, fn(found) {
        Order(..found, tax: Some(tax), total: goods + shipping + tax)
      })
    CheckoutAbandoned(order:) ->
      Data(..data, orders: table.delete(data.orders, order))
    OrderPlaced(order:, pay_by:, ..) ->
      case table.get(data.orders, order) {
        Ok(found) -> {
          let placed = Order(..found, status: AwaitingStock, pay_by:)
          let coupons = case found.coupon {
            Some(applied) -> use_coupon(data.coupons, applied.code)
            None -> data.coupons
          }
          let orders = table.insert(data.orders, order, placed)
          Data(..data, orders:, coupons:)
        }
        Error(Nil) -> data
      }
    PaymentRequested(order:, ..) -> set_status(data, order, AwaitingPayment)
    OrderConfirmed(order:, ..) -> set_status(data, order, Confirmed)
    OrderCancelled(order:, reason:, ..) ->
      set_status(data, order, Cancelled(reason:))
    OrderShipped(order:, ..) -> set_status(data, order, Shipped)
    OrderDelivered(order:, return_by:, ..) ->
      update(data, order, fn(found) {
        Order(..found, status: Delivered, return_by:)
      })
    OrderClosed(order:) -> set_status(data, order, Closed)
    ReturnRequested(order:, reason:, amount:, at:) -> {
      let new =
        ReturnRequest(
          reason:,
          status: Requested,
          amount:,
          requested_at: at,
          ship_back_by: at,
        )
      let data = set_status(data, order, ReturnOpen)
      Data(..data, returns: table.insert(data.returns, order, new))
    }
    ReturnWithdrawn(order:) -> end_return(data, order, Withdrawn, Delivered)
    ReturnAccepted(order:, ship_back_by:, ..) ->
      update_return(data, order, fn(found) {
        ReturnRequest(..found, status: Accepted, ship_back_by:)
      })
    ReturnRejected(order:) -> end_return(data, order, Rejected, Delivered)
    ReturnLapsed(order:) -> end_return(data, order, Lapsed, Delivered)
    ReturnReceived(order:) -> end_return(data, order, Received, Returned)
    RefundGranted(order:, amount:) ->
      update(data, order, fn(found) {
        Order(..found, refunded: found.refunded + amount)
      })
    RefundReversed(order:, amount:) ->
      update(data, order, fn(found) {
        Order(..found, refunded: found.refunded - amount)
      })
    CouponCreated(code:, coupon:) ->
      Data(..data, coupons: table.insert(data.coupons, code, coupon))
    CouponDeactivated(code:) ->
      case table.get(data.coupons, code) {
        Ok(found) -> {
          let ended = Coupon(..found, active: False)
          Data(..data, coupons: table.insert(data.coupons, code, ended))
        }
        Error(Nil) -> data
      }
    PriceHeard(sku:, price:) ->
      set_listing(data, sku, case table.get(data.listings, sku) {
        Ok(found) -> Listing(..found, price:)
        Error(Nil) -> Listing(price:, listed: False, in_stock: True)
      })
    ProductListed(sku:, price:) ->
      set_listing(data, sku, case table.get(data.listings, sku) {
        Ok(found) -> Listing(..found, price:, listed: True)
        Error(Nil) -> Listing(price:, listed: True, in_stock: True)
      })
    ProductDelisted(sku:) ->
      update_listing(data, sku, fn(found) { Listing(..found, listed: False) })
    AvailabilityHeard(sku:, in_stock:) ->
      update_listing(data, sku, fn(found) { Listing(..found, in_stock:) })
    RateHeard(method:, fee:) ->
      Data(..data, rates: table.insert(data.rates, method, fee))
    TaxAsked(..) | RefundSent(..) | ConfirmationResent(..) -> data
  }
}

/// Changes a checkout and works its sums out again. The tax quoted for the
/// checkout as it was no longer holds, so the checkout waits for a new one.
fn reprice(data: Data, order: Id, change: fn(Order) -> Order) -> Data {
  update(data, order, fn(found) {
    let changed = change(found)
    let subtotal = subtotal_of(changed.lines)
    let discount = case changed.coupon {
      Some(applied) if applied.amount_off < subtotal -> applied.amount_off
      Some(_) -> subtotal
      None -> 0
    }
    Order(
      ..changed,
      subtotal:,
      discount:,
      tax: None,
      total: subtotal - discount + changed.shipping_fee,
    )
  })
}

pub fn subtotal_of(lines: Bag(Line)) -> Int {
  bag.sum(lines, of: fn(line) { line.quantity * line.unit_price })
}

fn use_coupon(
  coupons: Table(String, Coupon),
  code: String,
) -> Table(String, Coupon) {
  case table.get(coupons, code) {
    Ok(found) ->
      table.insert(
        coupons,
        code,
        Coupon(..found, uses_left: found.uses_left - 1),
      )
    Error(Nil) -> coupons
  }
}

fn set_status(data: Data, order: Id, status: Status) -> Data {
  update(data, order, fn(found) { Order(..found, status:) })
}

fn update(data: Data, order: Id, change: fn(Order) -> Order) -> Data {
  case table.get(data.orders, order) {
    Ok(found) ->
      Data(..data, orders: table.insert(data.orders, order, change(found)))
    Error(Nil) -> data
  }
}

/// Ends the order's return with `outcome`, and moves the order to `status`.
fn end_return(
  data: Data,
  order: Id,
  outcome: ReturnStatus,
  status: Status,
) -> Data {
  update_return(set_status(data, order, status), order, fn(found) {
    ReturnRequest(..found, status: outcome)
  })
}

fn update_return(
  data: Data,
  order: Id,
  change: fn(ReturnRequest) -> ReturnRequest,
) -> Data {
  case table.get(data.returns, order) {
    Ok(found) ->
      Data(..data, returns: table.insert(data.returns, order, change(found)))
    Error(Nil) -> data
  }
}

fn set_listing(data: Data, sku: String, listing: Listing) -> Data {
  Data(..data, listings: table.insert(data.listings, sku, listing))
}

fn update_listing(
  data: Data,
  sku: String,
  change: fn(Listing) -> Listing,
) -> Data {
  case table.get(data.listings, sku) {
    Ok(found) -> set_listing(data, sku, change(found))
    Error(Nil) -> data
  }
}

/// Waiting for stock or payment: the payment window runs.
pub fn is_open(status: Status) -> Bool {
  case status {
    AwaitingStock | AwaitingPayment -> True
    _ -> False
  }
}

/// Placed and not yet handed to the carrier, so it can still be cancelled.
pub fn is_cancellable(status: Status) -> Bool {
  case status {
    AwaitingStock | AwaitingPayment | Confirmed -> True
    _ -> False
  }
}

/// Paid for, and not cancelled.
pub fn is_paid(status: Status) -> Bool {
  case status {
    Confirmed | Shipped | Delivered | ReturnOpen | Returned | Closed -> True
    _ -> False
  }
}

pub fn is_open_return(status: ReturnStatus) -> Bool {
  status == Requested || status == Accepted
}

/// The event that leaves the customer with an order, which closes at once
/// where its return window has passed meanwhile.
pub fn keep_order(
  data: Data,
  order: Id,
  event: Event,
  now: Instant,
) -> List(Event) {
  case table.get(data.orders, order) {
    Ok(found) ->
      case instant.is_before(now, found.return_by) {
        True -> [event]
        False -> [event, OrderClosed(order:)]
      }
    Error(Nil) -> [event]
  }
}

fn tax_or_zero(tax: Option(Int)) -> Int {
  case tax {
    Some(amount) -> amount
    None -> 0
  }
}

type Always =
  Rule(fn(Data, OwnPast(Event)) -> Bool)

pub fn every_price_is_positive() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.listings, satisfying: fn(_sku, listing) { listing.price > 0 })
  })
}

pub fn every_rate_is_0_to_the_most_a_fee_can_be() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.rates, satisfying: fn(_method, fee) {
      fee >= 0 && fee <= max_fee
    })
  })
}

pub fn every_line_is_1_to_10_units_at_a_positive_price() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.orders, satisfying: fn(_order, found) {
      bag.all(found.lines, satisfying: fn(line) {
        line.quantity >= 1
        && line.quantity <= max_quantity
        && line.unit_price > 0
      })
    })
  })
}

pub fn every_subtotal_is_the_sum_of_its_lines() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.orders, satisfying: fn(_order, found) {
      found.subtotal == subtotal_of(found.lines)
    })
  })
}

pub fn no_discount_exceeds_its_subtotal() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.orders, satisfying: fn(_order, found) {
      found.discount >= 0 && found.discount <= found.subtotal
    })
  })
}

pub fn every_coupon_on_a_checkout_takes_money_off() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.orders, satisfying: fn(_order, found) {
      case found.coupon {
        Some(applied) -> applied.amount_off > 0
        None -> True
      }
    })
  })
}

pub fn every_total_adds_up() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.orders, satisfying: fn(_order, found) {
      found.total
      == found.subtotal
      - found.discount
      + found.shipping_fee
      + tax_or_zero(found.tax)
    })
  })
}

pub fn no_fee_or_tax_is_negative() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.orders, satisfying: fn(_order, found) {
      found.shipping_fee >= 0 && tax_or_zero(found.tax) >= 0
    })
  })
}

pub fn every_placed_order_is_ready_to_ship() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.orders, satisfying: fn(_order, found) {
      found.status == Draft
      || {
        bag.size(found.lines) >= 1
        && found.shipping_address != None
        && found.billing_address != None
        && found.shipping_method != None
        && found.tax != None
      }
    })
  })
}

pub fn every_placed_total_is_positive() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.orders, satisfying: fn(_order, found) {
      found.status == Draft || found.total > 0
    })
  })
}

pub fn no_refund_exceeds_the_total() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.orders, satisfying: fn(_order, found) {
      found.refunded >= 0 && found.refunded <= found.total
    })
  })
}

pub fn no_unpaid_order_is_refunded() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.orders, satisfying: fn(_order, found) {
      case found.status {
        Draft | AwaitingStock | AwaitingPayment -> found.refunded == 0
        _ -> True
      }
    })
  })
}

pub fn every_coupon_takes_money_off() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.coupons, satisfying: fn(_code, coupon) {
      coupon.amount_off > 0 && coupon.min_subtotal >= 0 && coupon.uses_left >= 0
    })
  })
}

pub fn every_return_is_of_a_delivered_order() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.returns, satisfying: fn(order, _request) {
      case table.get(data.orders, order) {
        Ok(found) ->
          case found.status {
            Delivered | ReturnOpen | Returned | Closed -> True
            _ -> False
          }
        Error(Nil) -> False
      }
    })
  })
}

pub fn an_order_awaiting_a_return_has_an_open_return() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.orders, satisfying: fn(order, found) {
      case found.status, table.get(data.returns, order) {
        ReturnOpen, Ok(request) -> is_open_return(request.status)
        ReturnOpen, Error(Nil) -> False
        _, _ -> True
      }
    })
  })
}

pub fn an_open_return_holds_its_order() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.returns, satisfying: fn(order, request) {
      case is_open_return(request.status), table.get(data.orders, order) {
        True, Ok(found) -> found.status == ReturnOpen
        True, Error(Nil) -> False
        False, _ -> True
      }
    })
  })
}

pub fn no_return_amount_is_negative() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.returns, satisfying: fn(_order, request) {
      request.amount >= 0
    })
  })
}

pub fn each_order_placed_is_open_confirmed_or_cancelled() -> Always {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    bag.all(own.events, satisfying: fn(event) {
      case event.message {
        OrderPlaced(order:, pay_by:, ..) ->
          pay_by == instant.add(event.at, time_to_pay())
          && {
            was_confirmed_or_cancelled(own, order)
            || case table.get(data.orders, order) {
              Ok(found) -> is_open(found.status) && found.pay_by == pay_by
              Error(Nil) -> False
            }
          }
        _ -> True
      }
    })
  })
}

pub fn was_confirmed_or_cancelled(own: OwnPast(Event), id: Id) -> Bool {
  bag.any(own.events, satisfying: fn(event) {
    case event.message {
      OrderConfirmed(order:, ..) | OrderCancelled(order:, ..) -> order == id
      _ -> False
    }
  })
}

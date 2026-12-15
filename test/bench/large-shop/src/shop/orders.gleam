//// Orders: customers check out and place orders, return what they bought,
//// and staff run coupons, cancellations, returns and refunds.
////
//// This module holds what other services see of orders: its data, and the
//// topics `order_events` and `after_sale_events` with the events they
//// carry. `orders/service.gleam` defines the service.

import gleam/option
import tazuna
import tazuna/bag
import tazuna/instant
import tazuna/table

/// So many units of a product at the price the customer saw, in cents.
pub type Line {
  Line(sku: String, quantity: Int, unit_price: Int)
}

pub type Country {
  Japan
  UnitedStates
  Germany
}

/// The app parses an address at its boundary, so the spec sees its parts.
pub type Address {
  Address(name: String, street: String, city: String, country: Country)
}

pub type ShippingMethod {
  Ground
  Express
  Pickup
}

pub type Status {
  /// The customer is still checking out.
  Draft
  AwaitingStock
  AwaitingPayment
  Confirmed
  Shipped
  Delivered
  ReturnRequested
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
    lines: bag.Bag(Line),
    coupon: option.Option(AppliedCoupon),
    shipping_address: option.Option(Address),
    billing_address: option.Option(Address),
    shipping_method: option.Option(ShippingMethod),
    shipping_fee: Int,
    tax: option.Option(Int),
    subtotal: Int,
    discount: Int,
    total: Int,
    refunded: Int,
    status: Status,
    pay_by: instant.Instant,
    return_by: instant.Instant,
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
    requested_at: instant.Instant,
    ship_back_by: instant.Instant,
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
    orders: table.Table(tazuna.Id, Order),
    listings: table.Table(String, Listing),
    coupons: table.Table(String, Coupon),
    returns: table.Table(tazuna.Id, ReturnRequest),
    rates: table.Table(ShippingMethod, Int),
  )
}

pub fn order_events() -> tazuna.Topic(OrderEvent) {
  tazuna.topic()
}

pub type OrderEvent {
  /// Hold these lines for the order.
  OrderOpened(order: tazuna.Id, lines: bag.Bag(Line))
  /// The stock is held; charge the customer this many cents.
  PaymentDue(order: tazuna.Id, amount: Int)
  /// The order is paid, so its held stock is sold.
  OrderPaid(order: tazuna.Id)
  /// The order will not go ahead: release its stock and return its money.
  OrderWithdrawn(order: tazuna.Id)
  /// Ship these lines to this address.
  ShipmentDue(
    order: tazuna.Id,
    address: Address,
    method: ShippingMethod,
    lines: bag.Bag(Line),
  )
}

pub fn after_sale_events() -> tazuna.Topic(AfterSaleEvent) {
  tazuna.topic()
}

pub type AfterSaleEvent {
  /// Send the customer a label to return the order from this address.
  ReturnApproved(order: tazuna.Id, from: Address)
  /// Refund the customer this many cents of the order.
  RefundDue(order: tazuna.Id, amount: Int)
}

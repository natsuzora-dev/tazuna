//// The events that write orders' data, and the rules the data keep.

import gleam/option
import shop/catalog
import shop/inventory
import shop/orders
import shop/payments
import shop/shipping
import tazuna
import tazuna/bag
import tazuna/duration
import tazuna/instant
import tazuna/table

pub type Event {
  CheckoutStarted(order: tazuna.Id, email: String)
  LineAdded(order: tazuna.Id, line: orders.Line)
  LineRemoved(order: tazuna.Id, sku: String)
  QuantityChanged(order: tazuna.Id, sku: String, quantity: Int)
  CouponApplied(order: tazuna.Id, coupon: orders.AppliedCoupon)
  CouponRemoved(order: tazuna.Id)
  EmailChanged(order: tazuna.Id, email: String)
  ShippingAddressSet(order: tazuna.Id, address: orders.Address)
  BillingAddressSet(order: tazuna.Id, address: orders.Address)
  ShippingMethodChosen(
    order: tazuna.Id,
    method: orders.ShippingMethod,
    fee: Int,
  )
  /// The tax service's quote for a checkout of these goods and shipping.
  TaxQuoted(order: tazuna.Id, goods: Int, shipping: Int, tax: Int)
  CheckoutAbandoned(order: tazuna.Id)
  OrderPlaced(
    order: tazuna.Id,
    email: String,
    lines: bag.Bag(orders.Line),
    total: Int,
  )
  PaymentRequested(order: tazuna.Id, amount: Int)
  OrderConfirmed(order: tazuna.Id)
  OrderCancelled(order: tazuna.Id, reason: orders.Reason)
  OrderShipped(order: tazuna.Id, tracking: String)
  OrderDelivered(order: tazuna.Id)
  OrderClosed(order: tazuna.Id)
  ReturnRequested(order: tazuna.Id, reason: orders.ReturnReason, amount: Int)
  ReturnWithdrawn(order: tazuna.Id)
  ReturnAccepted(order: tazuna.Id)
  ReturnRejected(order: tazuna.Id)
  ReturnLapsed(order: tazuna.Id)
  ReturnReceived(order: tazuna.Id)
  RefundGranted(order: tazuna.Id, amount: Int)
  RefundReversed(order: tazuna.Id, amount: Int)
  ConfirmationResent(order: tazuna.Id)
  CouponCreated(code: String, coupon: orders.Coupon)
  CouponDeactivated(code: String)
  PriceNews(news: catalog.PriceEvent)
  ProductNews(news: catalog.ProductEvent)
  StockNews(news: inventory.StockEvent)
  AvailabilityNews(news: inventory.AvailabilityEvent)
  PaymentNews(news: payments.PaymentEvent)
  RefundNews(news: payments.RefundEvent)
  ShipmentNews(news: shipping.ShipmentEvent)
  ReturnParcelNews(news: shipping.ReturnParcelEvent)
  RateNews(news: shipping.RateEvent)
}

pub const max_quantity: Int = 10

pub const max_fee: Int = 100_000

pub fn time_to_pay() -> duration.Duration {
  duration.minutes(15)
}

pub fn time_to_return() -> duration.Duration {
  duration.hours(720)
}

pub fn time_to_ship_back() -> duration.Duration {
  duration.hours(336)
}

pub fn apply(
  ctx: tazuna.ApplyContext(orders.Data),
  event: Event,
) -> orders.Data {
  let data = ctx.data
  case event {
    CheckoutStarted(order:, email:) ->
      orders.Data(
        ..data,
        orders: table.insert(
          data.orders,
          order,
          orders.Order(
            email:,
            lines: bag.from_list([]),
            coupon: option.None,
            shipping_address: option.None,
            billing_address: option.None,
            shipping_method: option.None,
            shipping_fee: 0,
            tax: option.None,
            subtotal: 0,
            discount: 0,
            total: 0,
            refunded: 0,
            status: orders.Draft,
            pay_by: ctx.now,
            return_by: ctx.now,
          ),
        ),
      )
    LineAdded(order:, line:) ->
      reprice(data, order, fn(found) {
        orders.Order(..found, lines: bag.insert(found.lines, line))
      })
    LineRemoved(order:, sku:) ->
      reprice(data, order, fn(found) {
        orders.Order(
          ..found,
          lines: bag.filter(found.lines, keeping: fn(line) { line.sku != sku }),
        )
      })
    QuantityChanged(order:, sku:, quantity:) ->
      reprice(data, order, fn(found) {
        orders.Order(
          ..found,
          lines: bag.map(found.lines, with: fn(line) {
            case line.sku == sku {
              True -> orders.Line(..line, quantity:)
              False -> line
            }
          }),
        )
      })
    CouponApplied(order:, coupon:) ->
      reprice(data, order, fn(found) {
        orders.Order(..found, coupon: option.Some(coupon))
      })
    CouponRemoved(order:) ->
      reprice(data, order, fn(found) {
        orders.Order(..found, coupon: option.None)
      })
    EmailChanged(order:, email:) ->
      update(data, order, fn(found) { orders.Order(..found, email:) })
    ShippingAddressSet(order:, address:) ->
      reprice(data, order, fn(found) {
        orders.Order(..found, shipping_address: option.Some(address))
      })
    BillingAddressSet(order:, address:) ->
      update(data, order, fn(found) {
        orders.Order(..found, billing_address: option.Some(address))
      })
    ShippingMethodChosen(order:, method:, fee:) ->
      reprice(data, order, fn(found) {
        orders.Order(
          ..found,
          shipping_method: option.Some(method),
          shipping_fee: fee,
        )
      })
    TaxQuoted(order:, goods:, shipping:, tax:) ->
      update(data, order, fn(found) {
        case
          found.status == orders.Draft
          && goods == found.subtotal - found.discount
          && shipping == found.shipping_fee
          && tax >= 0
        {
          True ->
            orders.Order(
              ..found,
              tax: option.Some(tax),
              total: goods + shipping + tax,
            )
          False -> found
        }
      })
    CheckoutAbandoned(order:) ->
      orders.Data(..data, orders: table.delete(data.orders, order))
    OrderPlaced(order:, ..) ->
      case table.get(data.orders, order) {
        Ok(found) ->
          orders.Data(
            ..data,
            orders: table.insert(
              data.orders,
              order,
              orders.Order(
                ..found,
                status: orders.AwaitingStock,
                pay_by: instant.add(ctx.now, time_to_pay()),
              ),
            ),
            coupons: case found.coupon {
              option.Some(applied) -> use_coupon(data.coupons, applied.code)
              option.None -> data.coupons
            },
          )
        Error(Nil) -> data
      }
    PaymentRequested(order:, ..) ->
      set_status(data, order, orders.AwaitingPayment)
    OrderConfirmed(order:) -> set_status(data, order, orders.Confirmed)
    OrderCancelled(order:, reason:) ->
      set_status(data, order, orders.Cancelled(reason:))
    OrderShipped(order:, ..) -> set_status(data, order, orders.Shipped)
    OrderDelivered(order:) ->
      update(data, order, fn(found) {
        orders.Order(
          ..found,
          status: orders.Delivered,
          return_by: instant.add(ctx.now, time_to_return()),
        )
      })
    OrderClosed(order:) -> set_status(data, order, orders.Closed)
    ReturnRequested(order:, reason:, amount:) -> {
      let data = set_status(data, order, orders.ReturnRequested)
      orders.Data(
        ..data,
        returns: table.insert(
          data.returns,
          order,
          orders.ReturnRequest(
            reason:,
            status: orders.Requested,
            amount:,
            requested_at: ctx.now,
            ship_back_by: ctx.now,
          ),
        ),
      )
    }
    ReturnWithdrawn(order:) ->
      close_return(data, order, orders.Withdrawn, orders.Delivered)
    ReturnAccepted(order:) ->
      update_return(data, order, fn(found) {
        orders.ReturnRequest(
          ..found,
          status: orders.Accepted,
          ship_back_by: instant.add(ctx.now, time_to_ship_back()),
        )
      })
    ReturnRejected(order:) ->
      close_return(data, order, orders.Rejected, orders.Delivered)
    ReturnLapsed(order:) ->
      close_return(data, order, orders.Lapsed, orders.Delivered)
    ReturnReceived(order:) ->
      close_return(data, order, orders.Received, orders.Returned)
    RefundGranted(order:, amount:) ->
      update(data, order, fn(found) {
        orders.Order(..found, refunded: found.refunded + amount)
      })
    RefundReversed(order:, amount:) ->
      update(data, order, fn(found) {
        orders.Order(..found, refunded: found.refunded - amount)
      })
    ConfirmationResent(..) -> data
    CouponCreated(code:, coupon:) ->
      orders.Data(..data, coupons: table.insert(data.coupons, code, coupon))
    CouponDeactivated(code:) ->
      case table.get(data.coupons, code) {
        Ok(found) ->
          orders.Data(
            ..data,
            coupons: table.insert(
              data.coupons,
              code,
              orders.Coupon(..found, active: False),
            ),
          )
        Error(Nil) -> data
      }
    PriceNews(news: catalog.PriceChanged(sku:, price:)) ->
      case price > 0, table.get(data.listings, sku) {
        True, Ok(found) ->
          set_listing(data, sku, orders.Listing(..found, price:))
        True, Error(Nil) ->
          set_listing(
            data,
            sku,
            orders.Listing(price:, listed: False, in_stock: True),
          )
        False, _ -> data
      }
    ProductNews(news: catalog.ProductListed(sku:, price:)) ->
      case price > 0, table.get(data.listings, sku) {
        True, Ok(found) ->
          set_listing(data, sku, orders.Listing(..found, price:, listed: True))
        True, Error(Nil) ->
          set_listing(
            data,
            sku,
            orders.Listing(price:, listed: True, in_stock: True),
          )
        False, _ -> data
      }
    ProductNews(news: catalog.ProductDelisted(sku:))
    | ProductNews(news: catalog.ProductArchived(sku:)) ->
      update_listing(data, sku, fn(found) {
        orders.Listing(..found, listed: False)
      })
    AvailabilityNews(news: inventory.OutOfStock(sku:)) ->
      update_listing(data, sku, fn(found) {
        orders.Listing(..found, in_stock: False)
      })
    AvailabilityNews(news: inventory.BackInStock(sku:)) ->
      update_listing(data, sku, fn(found) {
        orders.Listing(..found, in_stock: True)
      })
    RateNews(news: shipping.RateSet(method:, fee:)) ->
      case fee >= 0 && fee <= max_fee {
        True ->
          orders.Data(..data, rates: table.insert(data.rates, method, fee))
        False -> data
      }
    StockNews(..)
    | PaymentNews(..)
    | RefundNews(..)
    | ShipmentNews(..)
    | ReturnParcelNews(..) -> data
  }
}

/// Changes a checkout and works its sums out again. The tax quoted for the
/// checkout as it was no longer holds, so the checkout waits for a new one.
fn reprice(
  data: orders.Data,
  order: tazuna.Id,
  change: fn(orders.Order) -> orders.Order,
) -> orders.Data {
  update(data, order, fn(found) {
    let changed = change(found)
    let subtotal = subtotal_of(changed.lines)
    let discount = case changed.coupon {
      option.Some(applied) if applied.amount_off < subtotal -> applied.amount_off
      option.Some(_) -> subtotal
      option.None -> 0
    }
    orders.Order(
      ..changed,
      subtotal:,
      discount:,
      tax: option.None,
      total: subtotal - discount + changed.shipping_fee,
    )
  })
}

pub fn subtotal_of(lines: bag.Bag(orders.Line)) -> Int {
  bag.sum(lines, of: fn(line) { line.quantity * line.unit_price })
}

fn use_coupon(
  coupons: table.Table(String, orders.Coupon),
  code: String,
) -> table.Table(String, orders.Coupon) {
  case table.get(coupons, code) {
    Ok(found) ->
      table.insert(
        coupons,
        code,
        orders.Coupon(..found, uses_left: found.uses_left - 1),
      )
    Error(Nil) -> coupons
  }
}

fn set_status(
  data: orders.Data,
  order: tazuna.Id,
  status: orders.Status,
) -> orders.Data {
  update(data, order, fn(found) { orders.Order(..found, status:) })
}

fn update(
  data: orders.Data,
  order: tazuna.Id,
  change: fn(orders.Order) -> orders.Order,
) -> orders.Data {
  case table.get(data.orders, order) {
    Ok(found) ->
      orders.Data(
        ..data,
        orders: table.insert(data.orders, order, change(found)),
      )
    Error(Nil) -> data
  }
}

/// Ends the order's return with `outcome`, and moves the order to `status`.
fn close_return(
  data: orders.Data,
  order: tazuna.Id,
  outcome: orders.ReturnStatus,
  status: orders.Status,
) -> orders.Data {
  let data = set_status(data, order, status)
  update_return(data, order, fn(found) {
    orders.ReturnRequest(..found, status: outcome)
  })
}

fn update_return(
  data: orders.Data,
  order: tazuna.Id,
  change: fn(orders.ReturnRequest) -> orders.ReturnRequest,
) -> orders.Data {
  case table.get(data.returns, order) {
    Ok(found) ->
      orders.Data(
        ..data,
        returns: table.insert(data.returns, order, change(found)),
      )
    Error(Nil) -> data
  }
}

fn set_listing(
  data: orders.Data,
  sku: String,
  listing: orders.Listing,
) -> orders.Data {
  orders.Data(..data, listings: table.insert(data.listings, sku, listing))
}

fn update_listing(
  data: orders.Data,
  sku: String,
  change: fn(orders.Listing) -> orders.Listing,
) -> orders.Data {
  case table.get(data.listings, sku) {
    Ok(found) -> set_listing(data, sku, change(found))
    Error(Nil) -> data
  }
}

/// Waiting for stock or payment: the payment window runs.
pub fn is_open(status: orders.Status) -> Bool {
  case status {
    orders.AwaitingStock | orders.AwaitingPayment -> True
    _ -> False
  }
}

/// Placed and not yet handed to the carrier, so it can still be cancelled.
pub fn is_cancellable(status: orders.Status) -> Bool {
  case status {
    orders.AwaitingStock | orders.AwaitingPayment | orders.Confirmed -> True
    _ -> False
  }
}

/// Paid for, and not cancelled.
pub fn is_paid(status: orders.Status) -> Bool {
  case status {
    orders.Confirmed
    | orders.Shipped
    | orders.Delivered
    | orders.ReturnRequested
    | orders.Returned
    | orders.Closed -> True
    _ -> False
  }
}

pub fn is_open_return(status: orders.ReturnStatus) -> Bool {
  status == orders.Requested || status == orders.Accepted
}

fn tax_or_zero(tax: option.Option(Int)) -> Int {
  case tax {
    option.Some(amount) -> amount
    option.None -> 0
  }
}

pub fn invariants() -> List(tazuna.Rule(orders.Data)) {
  [
    tazuna.rule("every_price_is_positive", fn(data: orders.Data) {
      table.all(data.listings, satisfying: fn(_sku, listing) {
        listing.price > 0
      })
    }),
    tazuna.rule(
      "every_rate_is_0_to_the_most_a_fee_can_be",
      fn(data: orders.Data) {
        table.all(data.rates, satisfying: fn(_method, fee) {
          fee >= 0 && fee <= max_fee
        })
      },
    ),
    tazuna.rule(
      "every_line_is_1_to_10_units_at_a_positive_price",
      fn(data: orders.Data) {
        table.all(data.orders, satisfying: fn(_order, found) {
          bag.all(found.lines, satisfying: fn(line) {
            line.quantity >= 1
            && line.quantity <= max_quantity
            && line.unit_price > 0
          })
        })
      },
    ),
    tazuna.rule("every_subtotal_is_the_sum_of_its_lines", fn(data: orders.Data) {
      table.all(data.orders, satisfying: fn(_order, found) {
        found.subtotal == subtotal_of(found.lines)
      })
    }),
    tazuna.rule("no_discount_exceeds_its_subtotal", fn(data: orders.Data) {
      table.all(data.orders, satisfying: fn(_order, found) {
        found.discount >= 0 && found.discount <= found.subtotal
      })
    }),
    tazuna.rule("every_total_adds_up", fn(data: orders.Data) {
      table.all(data.orders, satisfying: fn(_order, found) {
        found.total
        == found.subtotal
        - found.discount
        + found.shipping_fee
        + tax_or_zero(found.tax)
      })
    }),
    tazuna.rule("no_fee_or_tax_is_negative", fn(data: orders.Data) {
      table.all(data.orders, satisfying: fn(_order, found) {
        found.shipping_fee >= 0 && tax_or_zero(found.tax) >= 0
      })
    }),
    tazuna.rule("every_placed_order_is_ready_to_ship", fn(data: orders.Data) {
      table.all(data.orders, satisfying: fn(_order, found) {
        case found.status {
          orders.Draft -> True
          _ ->
            bag.size(found.lines) >= 1
            && found.shipping_address != option.None
            && found.billing_address != option.None
            && found.shipping_method != option.None
            && found.tax != option.None
        }
      })
    }),
    tazuna.rule("every_placed_total_is_positive", fn(data: orders.Data) {
      table.all(data.orders, satisfying: fn(_order, found) {
        found.status == orders.Draft || found.total > 0
      })
    }),
    tazuna.rule("no_refund_exceeds_the_total", fn(data: orders.Data) {
      table.all(data.orders, satisfying: fn(_order, found) {
        found.refunded >= 0 && found.refunded <= found.total
      })
    }),
    tazuna.rule("no_unpaid_order_is_refunded", fn(data: orders.Data) {
      table.all(data.orders, satisfying: fn(_order, found) {
        case found.status {
          orders.Draft | orders.AwaitingStock | orders.AwaitingPayment ->
            found.refunded == 0
          _ -> True
        }
      })
    }),
    tazuna.rule("every_coupon_takes_money_off", fn(data: orders.Data) {
      table.all(data.coupons, satisfying: fn(_code, coupon) {
        coupon.amount_off > 0
        && coupon.min_subtotal >= 0
        && coupon.uses_left >= 0
      })
    }),
    tazuna.rule("every_return_is_of_a_delivered_order", fn(data: orders.Data) {
      table.all(data.returns, satisfying: fn(order, _found) {
        case table.get(data.orders, order) {
          Ok(found) ->
            found.status == orders.Delivered
            || found.status == orders.ReturnRequested
            || found.status == orders.Returned
            || found.status == orders.Closed
          Error(Nil) -> False
        }
      })
    }),
    tazuna.rule(
      "an_order_awaiting_a_return_has_an_open_return",
      fn(data: orders.Data) {
        table.all(data.orders, satisfying: fn(order, found) {
          case found.status, table.get(data.returns, order) {
            orders.ReturnRequested, Ok(request) ->
              is_open_return(request.status)
            orders.ReturnRequested, Error(Nil) -> False
            _, _ -> True
          }
        })
      },
    ),
    tazuna.rule("an_open_return_holds_its_order", fn(data: orders.Data) {
      table.all(data.returns, satisfying: fn(order, request) {
        case is_open_return(request.status), table.get(data.orders, order) {
          True, Ok(found) -> found.status == orders.ReturnRequested
          True, Error(Nil) -> False
          False, _ -> True
        }
      })
    }),
    tazuna.rule("no_return_amount_is_negative", fn(data: orders.Data) {
      table.all(data.returns, satisfying: fn(_order, request) {
        request.amount >= 0
      })
    }),
  ]
}

//// Orders: customers check out and place orders, return what they bought,
//// and staff run coupons, cancellations, returns and refunds.

import gleam/option.{type Option, None, Some}
import shop/catalog.{type PriceEvent, type ProductEvent}
import shop/inventory.{
  type AvailabilityEvent, type StockEvent, StockReserved, StockShort,
}
import shop/mailer.{type Mail, Mail}
import shop/orders.{
  type AfterSaleEvent, type OrderEvent, OrderOpened, OrderPaid, OrderWithdrawn,
  PaymentDue, RefundDue, ReturnApproved, ShipmentDue,
}
import shop/orders/checkout
import shop/orders/commands
import shop/orders/queries
import shop/orders/state.{
  type Data, type Event, type Order, type ReturnRequest, type ShopReason,
  Accepted, AvailabilityHeard, AwaitingPayment, AwaitingStock, ByShop,
  ConfirmationResent, Confirmed, Data, Delivered, Draft, NoStock, NotPaidInTime,
  OrderCancelled, OrderClosed, OrderConfirmed, OrderDelivered, OrderPlaced,
  OrderShipped, PaymentDeclined, PaymentRequested, PriceHeard, ProductDelisted,
  ProductListed, RateHeard, RefundGranted, RefundReversed, RefundSent,
  ReturnAccepted, ReturnLapsed, ReturnReceived, Shipped, TaxAsked, TaxQuoted,
  is_open, keep_order, lateness_bound, time_to_pay, time_to_return,
}
import shop/payments.{
  type PaymentEvent, type RefundEvent, PaymentFailed, PaymentTaken, RefundFailed,
  RefundIssued,
}
import shop/shared.{max_fee}
import shop/shipping.{
  type RateEvent, type ReturnParcelEvent, type ShipmentEvent, ShipmentDelivered,
  ShipmentDispatched, ShipmentLost,
}
import shop/tax_service.{type TaxQuote, TaxRequest}
import tazuna.{
  type Deadline, type Id, type Input, type Output, type OwnPast, type Row,
  type Service, type Step, AtMost, NoLimit,
}
import tazuna/bag.{type Bag}
import tazuna/duration
import tazuna/instant.{type Instant}
import tazuna/table

pub fn service() -> Service {
  tazuna.service(
    "orders",
    start: Data(
      orders: table.new(),
      listings: table.new(),
      coupons: table.new(),
      returns: table.new(),
      rates: table.new(),
    ),
    apply: state.apply,
    inputs: [
      checkout.start_checkout(),
      checkout.add_line(),
      checkout.remove_line(),
      checkout.change_quantity(),
      checkout.apply_coupon(),
      checkout.remove_coupon(),
      checkout.set_email(),
      checkout.set_shipping_address(),
      checkout.set_billing_address(),
      checkout.choose_shipping_method(),
      checkout.abandon_checkout(),
      checkout.place_order(),
      commands.cancel_order(),
      commands.request_return(),
      commands.withdraw_return(),
      commands.create_coupon(),
      commands.deactivate_coupon(),
      commands.staff_cancel_order(),
      commands.accept_return(),
      commands.reject_return(),
      commands.refund_order(),
      commands.resend_confirmation(),
      queries.order_status(),
      queries.order_summary(),
      queries.checkout_total(),
      queries.open_orders_for(),
      queries.coupon_status(),
      hear_price(),
      hear_product(),
      hear_availability(),
      hear_rate(),
      hear_tax(),
      hear_stock(),
      hear_payment(),
      hear_refund(),
      hear_shipment(),
      hear_return_parcel(),
      order_is_not_paid(),
      return_window_closes(),
      return_does_not_arrive(),
    ],
    outputs: [tell_orders(), tell_after_sale(), ask_tax(), mail_customer()],
    always: [
      state.every_price_is_positive(),
      state.every_rate_is_0_to_the_most_a_fee_can_be(),
      state.every_line_is_1_to_10_units_at_a_positive_price(),
      state.every_subtotal_is_the_sum_of_its_lines(),
      state.no_discount_exceeds_its_subtotal(),
      state.every_coupon_on_a_checkout_takes_money_off(),
      state.every_total_adds_up(),
      state.no_fee_or_tax_is_negative(),
      state.every_placed_order_is_ready_to_ship(),
      state.every_placed_total_is_positive(),
      state.no_refund_exceeds_the_total(),
      state.no_unpaid_order_is_refunded(),
      state.every_coupon_takes_money_off(),
      state.every_return_is_of_a_delivered_order(),
      state.an_order_awaiting_a_return_has_an_open_return(),
      state.an_open_return_holds_its_order(),
      state.no_return_amount_is_negative(),
      state.each_order_placed_is_open_confirmed_or_cancelled(),
    ],
    deadlines: [],
    own_deadlines: [a_placed_order_is_confirmed_or_cancelled_in_time()],
  )
}

fn hear_price() -> Input(Data, Event) {
  tazuna.on_message(
    from: catalog.price_events(),
    late_by: NoLimit,
    events: fn(_data, news: PriceEvent, _step) {
      case news.price > 0 {
        True -> [PriceHeard(sku: news.sku, price: news.price)]
        False -> []
      }
    },
  )
}

fn hear_product() -> Input(Data, Event) {
  tazuna.on_message(
    from: catalog.product_events(),
    late_by: NoLimit,
    events: fn(_data, news: ProductEvent, _step) {
      case news {
        catalog.ProductListed(sku:, price:) if price > 0 -> [
          ProductListed(sku:, price:),
        ]
        catalog.ProductListed(..) -> []
        catalog.ProductDelisted(sku:) | catalog.ProductArchived(sku:) -> [
          ProductDelisted(sku:),
        ]
      }
    },
  )
}

fn hear_availability() -> Input(Data, Event) {
  tazuna.on_message(
    from: inventory.availability_events(),
    late_by: NoLimit,
    events: fn(_data, news: AvailabilityEvent, _step) {
      case news {
        inventory.OutOfStock(sku:) -> [AvailabilityHeard(sku:, in_stock: False)]
        inventory.BackInStock(sku:) -> [AvailabilityHeard(sku:, in_stock: True)]
      }
    },
  )
}

fn hear_rate() -> Input(Data, Event) {
  tazuna.on_message(
    from: shipping.rate_events(),
    late_by: NoLimit,
    events: fn(_data, news: RateEvent, _step) {
      case news.fee >= 0 && news.fee <= max_fee {
        True -> [RateHeard(method: news.method, fee: news.fee)]
        False -> []
      }
    },
  )
}

/// Takes a quote only for the checkout as it still stands.
fn hear_tax() -> Input(Data, Event) {
  tazuna.on_message(
    from: tax_service.quotes(),
    late_by: NoLimit,
    events: fn(data: Data, quote: TaxQuote, _step) {
      let TaxRequest(order:, goods:, shipping:, ..) = quote.asked
      case table.get(data.orders, order) {
        Ok(found)
          if found.status == Draft
          && goods == found.subtotal - found.discount
          && shipping == found.shipping_fee
          && quote.tax >= 0
        -> [TaxQuoted(order:, goods:, shipping:, tax: quote.tax)]
        _ -> []
      }
    },
  )
}

fn hear_stock() -> Input(Data, Event) {
  tazuna.on_message(
    from: inventory.stock_events(),
    late_by: NoLimit,
    events: fn(data: Data, news: StockEvent, _step) {
      case news {
        StockReserved(order:) ->
          case table.get(data.orders, order) {
            Ok(found) if found.status == AwaitingStock -> [
              PaymentRequested(order:, amount: found.total),
            ]
            _ -> []
          }
        StockShort(order:) -> cancel_open(data, order, NoStock)
      }
    },
  )
}

/// Cancels an order that still waits for stock or payment.
fn cancel_open(data: Data, order: Id, reason: ShopReason) -> List(Event) {
  case table.get(data.orders, order) {
    Ok(found)
      if found.status == AwaitingStock || found.status == AwaitingPayment
    -> [
      OrderCancelled(order:, email: found.email, reason: ByShop(reason:)),
    ]
    _ -> []
  }
}

fn hear_payment() -> Input(Data, Event) {
  tazuna.on_message(
    from: payments.payment_events(),
    late_by: NoLimit,
    events: fn(data: Data, news: PaymentEvent, _step) {
      case news {
        PaymentTaken(order:) ->
          case table.get(data.orders, order) {
            Ok(found) if found.status == AwaitingPayment -> [
              OrderConfirmed(
                order:,
                email: found.email,
                address: found.shipping_address,
                method: found.shipping_method,
                lines: found.lines,
              ),
            ]
            _ -> []
          }
        PaymentFailed(order:) -> cancel_open(data, order, PaymentDeclined)
      }
    },
  )
}

/// Tells the customer of a refund, and takes back one that the gateway
/// refused, so staff can grant it again. The amount comes from payments, so
/// it is checked against what was granted.
fn hear_refund() -> Input(Data, Event) {
  tazuna.on_message(
    from: payments.refund_events(),
    late_by: NoLimit,
    events: fn(data: Data, news: RefundEvent, _step) {
      case news {
        RefundIssued(order:, amount:) ->
          case table.get(data.orders, order) {
            Ok(found) -> [RefundSent(order:, email: found.email, amount:)]
            Error(Nil) -> []
          }
        RefundFailed(order:, amount:) ->
          case table.get(data.orders, order) {
            Ok(found) if amount > 0 && amount <= found.refunded -> [
              RefundReversed(order:, amount:),
            ]
            _ -> []
          }
      }
    },
  )
}

fn hear_shipment() -> Input(Data, Event) {
  tazuna.on_message(
    from: shipping.shipment_events(),
    late_by: NoLimit,
    events: fn(data: Data, news: ShipmentEvent, step: Step) {
      case news {
        ShipmentDispatched(order:, tracking:) ->
          case table.get(data.orders, order) {
            Ok(found) if found.status == Confirmed -> [
              OrderShipped(order:, email: found.email, tracking:),
            ]
            _ -> []
          }
        ShipmentDelivered(order:) ->
          case table.get(data.orders, order) {
            Ok(found) if found.status == Shipped -> {
              let return_by = instant.add(step.now, time_to_return())
              [OrderDelivered(order:, email: found.email, return_by:)]
            }
            _ -> []
          }
        ShipmentLost(..) -> []
      }
    },
  )
}

/// Takes back an accepted return the warehouse received, and refunds what
/// is left of the return's amount.
fn hear_return_parcel() -> Input(Data, Event) {
  tazuna.on_message(
    from: shipping.return_parcel_events(),
    late_by: NoLimit,
    events: fn(data: Data, news: ReturnParcelEvent, _step) {
      let order = news.order
      case table.get(data.orders, order), table.get(data.returns, order) {
        Ok(found), Ok(request) if request.status == Accepted -> {
          let left = found.total - found.refunded
          let amount = case request.amount < left {
            True -> request.amount
            False -> left
          }
          case amount > 0 {
            True -> [ReturnReceived(order:), RefundGranted(order:, amount:)]
            False -> [ReturnReceived(order:)]
          }
        }
        _, _ -> []
      }
    },
  )
}

fn order_is_not_paid() -> Input(Data, Event) {
  tazuna.on_timer(
    rows: fn(data: Data) { data.orders },
    due: fn(order: Order) -> Option(Instant) {
      case is_open(order.status) {
        True -> Some(order.pay_by)
        False -> None
      }
    },
    late_by: AtMost(lateness_bound()),
    events: fn(_data, row: Row(Id, Order), _step) {
      [
        OrderCancelled(
          order: row.key,
          email: row.value.email,
          reason: ByShop(reason: NotPaidInTime),
        ),
      ]
    },
  )
}

/// Closes a delivered order once its return window passes.
fn return_window_closes() -> Input(Data, Event) {
  tazuna.on_timer(
    rows: fn(data: Data) { data.orders },
    due: fn(order: Order) -> Option(Instant) {
      case order.status {
        Delivered -> Some(order.return_by)
        _ -> None
      }
    },
    late_by: AtMost(duration.hours(1)),
    events: fn(_data, row: Row(Id, Order), _step) {
      [OrderClosed(order: row.key)]
    },
  )
}

/// Ends an accepted return whose parcel did not come back in time.
fn return_does_not_arrive() -> Input(Data, Event) {
  tazuna.on_timer(
    rows: fn(data: Data) { data.returns },
    due: fn(request: ReturnRequest) -> Option(Instant) {
      case request.status {
        Accepted -> Some(request.ship_back_by)
        _ -> None
      }
    },
    late_by: AtMost(duration.hours(1)),
    events: fn(data: Data, row: Row(Id, ReturnRequest), step: Step) {
      keep_order(data, row.key, ReturnLapsed(order: row.key), step.now)
    },
  )
}

fn tell_orders() -> Output(Data, Event) {
  tazuna.send(
    to: orders.order_events(),
    messages: fn(event) -> Bag(OrderEvent) {
      bag.from_list(case event {
        OrderPlaced(order:, lines:, ..) -> [OrderOpened(order:, lines:)]
        PaymentRequested(order:, amount:) -> [PaymentDue(order:, amount:)]
        OrderConfirmed(
          order:,
          address: Some(address),
          method: Some(method),
          lines:,
          ..,
        ) -> [
          OrderPaid(order:),
          ShipmentDue(order:, address:, method:, lines:),
        ]
        OrderConfirmed(order:, ..) -> [OrderPaid(order:)]
        OrderCancelled(order:, ..) -> [OrderWithdrawn(order:)]
        _ -> []
      })
    },
    promises: [],
  )
}

fn tell_after_sale() -> Output(Data, Event) {
  tazuna.send(
    to: orders.after_sale_events(),
    messages: fn(event) -> Bag(AfterSaleEvent) {
      bag.from_list(case event {
        ReturnAccepted(order:, from: Some(from), ..) -> [
          ReturnApproved(order:, from:),
        ]
        RefundGranted(order:, amount:) -> [RefundDue(order:, amount:)]
        _ -> []
      })
    },
    promises: [],
  )
}

fn ask_tax() -> Output(Data, Event) {
  tazuna.send(
    to: tax_service.requests(),
    messages: fn(event) {
      bag.from_list(case event {
        TaxAsked(order:, country:, goods:, shipping:) -> [
          TaxRequest(order:, country:, goods:, shipping:),
        ]
        _ -> []
      })
    },
    promises: [],
  )
}

fn mail_customer() -> Output(Data, Event) {
  tazuna.send(
    to: mailer.order_mails(),
    messages: fn(event) -> Bag(Mail) {
      bag.from_list(case event {
        OrderConfirmed(order:, email:, ..)
        | ConfirmationResent(order:, email:) -> [
          Mail(to: email, about: mailer.OrderConfirmation(order:)),
        ]
        OrderCancelled(order:, email:, ..) -> [
          Mail(to: email, about: mailer.OrderCancellation(order:)),
        ]
        OrderShipped(order:, email:, tracking:) -> [
          Mail(to: email, about: mailer.OrderDispatched(order:, tracking:)),
        ]
        OrderDelivered(order:, email:, ..) -> [
          Mail(to: email, about: mailer.OrderDelivered(order:)),
        ]
        ReturnAccepted(order:, email:, ..) -> [
          Mail(to: email, about: mailer.ReturnAccepted(order:)),
        ]
        RefundSent(order:, email:, amount:) -> [
          Mail(to: email, about: mailer.RefundSent(order:, amount:)),
        ]
        _ -> []
      })
    },
    promises: [],
  )
}

fn a_placed_order_is_confirmed_or_cancelled_in_time() -> Deadline(
  OwnPast(Event),
) {
  tazuna.deadline(
    after: tazuna.own_events(),
    by: fn(event, at) {
      case event {
        OrderPlaced(..) ->
          Some(instant.add(at, duration.add(time_to_pay(), lateness_bound())))
        _ -> None
      }
    },
    done: fn(event, own) {
      case event {
        OrderPlaced(order:, ..) -> state.was_confirmed_or_cancelled(own, order)
        _ -> True
      }
    },
  )
}

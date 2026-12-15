//// The orders service, and the scope prove, explore and search check it in.

import shop/catalog
import shop/inventory
import shop/orders
import shop/orders/checkout
import shop/orders/commands
import shop/orders/deadlines
import shop/orders/machines
import shop/orders/queries
import shop/orders/reactions
import shop/orders/state
import shop/payments
import shop/shipping
import tazuna
import tazuna/table

pub fn service() -> tazuna.Service(orders.Data) {
  tazuna.service(
    name: "orders",
    initial: orders.Data(
      orders: table.new(),
      listings: table.new(),
      coupons: table.new(),
      returns: table.new(),
      rates: table.new(),
    ),
    apply: state.apply,
    declarations: [
      tazuna.declare_command(checkout.start_checkout()),
      tazuna.declare_command(checkout.add_line()),
      tazuna.declare_command(checkout.remove_line()),
      tazuna.declare_command(checkout.change_quantity()),
      tazuna.declare_command(checkout.apply_coupon()),
      tazuna.declare_command(checkout.remove_coupon()),
      tazuna.declare_command(checkout.set_email()),
      tazuna.declare_command(checkout.set_shipping_address()),
      tazuna.declare_command(checkout.set_billing_address()),
      tazuna.declare_command(checkout.choose_shipping_method()),
      tazuna.declare_command(checkout.abandon_checkout()),
      tazuna.declare_command(checkout.place_order()),
      tazuna.declare_command(commands.cancel_order()),
      tazuna.declare_command(commands.request_return()),
      tazuna.declare_command(commands.withdraw_return()),
      tazuna.declare_command(commands.create_coupon()),
      tazuna.declare_command(commands.deactivate_coupon()),
      tazuna.declare_command(commands.staff_cancel_order()),
      tazuna.declare_command(commands.accept_return()),
      tazuna.declare_command(commands.reject_return()),
      tazuna.declare_command(commands.refund_order()),
      tazuna.declare_command(commands.resend_confirmation()),
      tazuna.declare_own_command(commands.request_payment()),
      tazuna.declare_own_command(commands.confirm_order()),
      tazuna.declare_own_command(commands.cancel_order_for_reason()),
      tazuna.declare_own_command(commands.mark_shipped()),
      tazuna.declare_own_command(commands.mark_delivered()),
      tazuna.declare_own_command(commands.close_order()),
      tazuna.declare_own_command(commands.receive_return()),
      tazuna.declare_own_command(commands.expire_return()),
      tazuna.declare_own_command(commands.record_refund_failure()),
      tazuna.declare_query(queries.order_status()),
      tazuna.declare_query(queries.order_summary()),
      tazuna.declare_query(queries.checkout_total()),
      tazuna.declare_query(queries.open_orders_for()),
      tazuna.declare_query(queries.coupon_status()),
      tazuna.declare_topic(orders.order_events()),
      tazuna.declare_topic(orders.after_sale_events()),
    ],
    subscriptions: [
      tazuna.subscribe(to: catalog.price_events(), wrap: state.PriceNews),
      tazuna.subscribe(to: catalog.product_events(), wrap: state.ProductNews),
      tazuna.subscribe(to: inventory.stock_events(), wrap: state.StockNews),
      tazuna.subscribe(
        to: inventory.availability_events(),
        wrap: state.AvailabilityNews,
      ),
      tazuna.subscribe(to: payments.payment_events(), wrap: state.PaymentNews),
      tazuna.subscribe(to: payments.refund_events(), wrap: state.RefundNews),
      tazuna.subscribe(to: shipping.shipment_events(), wrap: state.ShipmentNews),
      tazuna.subscribe(
        to: shipping.return_parcel_events(),
        wrap: state.ReturnParcelNews,
      ),
      tazuna.subscribe(to: shipping.rate_events(), wrap: state.RateNews),
    ],
    machines: [machines.payment_window(), machines.order_flow()],
    reactions: [
      reactions.checkout(),
      reactions.tax_quoting(),
      reactions.customer_mail(),
    ],
    invariants: state.invariants(),
    deadlines: [
      deadlines.a_placed_order_is_confirmed_or_cancelled_in_time(),
    ],
    cascade_limit: 1,
  )
}

pub fn scope() -> tazuna.Scope {
  tazuna.scope(
    service: service(),
    bounds: tazuna.bounds(max_items: 2, except: [
      tazuna.bound(of: fn(data: orders.Data) { data.orders }, max_items: 3),
    ]),
    explore: tazuna.explore(
      max_depth: 6,
      max_states: 20_000,
      advances: [],
      values: tazuna.values(
        ints: [500],
        strings: ["MUG", "Ann"],
        dates: [],
        outside_ids: 1,
      ),
      except: [],
    ),
    search: tazuna.search(max_steps: 4),
  )
}

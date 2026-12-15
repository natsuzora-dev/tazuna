//// The shipping service, and the scope prove, explore and search check it in.

import shop/carrier
import shop/orders
import shop/shipping
import shop/shipping/commands
import shop/shipping/deadlines
import shop/shipping/machines
import shop/shipping/queries
import shop/shipping/reactions
import shop/shipping/state
import tazuna
import tazuna/table

pub fn service() -> tazuna.Service(shipping.Data) {
  tazuna.service(
    name: "shipping",
    initial: shipping.Data(
      shipments: table.new(),
      returns: table.new(),
      rates: table.new(),
    ),
    apply: state.apply,
    declarations: [
      tazuna.declare_command(commands.pack_shipment()),
      tazuna.declare_command(commands.dispatch_shipment()),
      tazuna.declare_command(commands.retry_label()),
      tazuna.declare_command(commands.correct_address()),
      tazuna.declare_command(commands.set_rate()),
      tazuna.declare_command(commands.reship_lost()),
      tazuna.declare_own_command(commands.create_shipment()),
      tazuna.declare_own_command(commands.cancel_shipment()),
      tazuna.declare_own_command(commands.confirm_delivery()),
      tazuna.declare_own_command(commands.report_lost()),
      tazuna.declare_own_command(commands.start_return()),
      tazuna.declare_own_command(commands.check_in_return()),
      tazuna.declare_query(queries.shipment_status()),
      tazuna.declare_query(queries.tracking_number()),
      tazuna.declare_query(queries.rate_for()),
      tazuna.declare_query(queries.parcels_in_transit()),
      tazuna.declare_topic(shipping.shipment_events()),
      tazuna.declare_topic(shipping.return_parcel_events()),
      tazuna.declare_topic(shipping.rate_events()),
    ],
    subscriptions: [
      tazuna.subscribe(to: orders.order_events(), wrap: state.OrderNews),
      tazuna.subscribe(
        to: orders.after_sale_events(),
        wrap: state.AfterSaleNews,
      ),
      tazuna.subscribe(to: carrier.tracking_events(), wrap: state.TrackingNews),
    ],
    machines: [machines.parcel()],
    reactions: [reactions.fulfilment()],
    invariants: state.invariants(),
    deadlines: [
      deadlines.a_dispatched_parcel_is_delivered_or_reported_lost_in_time(),
    ],
    cascade_limit: 1,
  )
}

pub fn scope() -> tazuna.Scope {
  tazuna.scope(
    service: service(),
    bounds: tazuna.bounds(max_items: 2, except: []),
    explore: tazuna.explore(
      max_depth: 6,
      max_states: 10_000,
      advances: [],
      values: tazuna.values(
        ints: [1],
        strings: ["Ann", "T-1"],
        dates: [],
        outside_ids: 1,
      ),
      except: [],
    ),
    search: tazuna.search(max_steps: 4),
  )
}

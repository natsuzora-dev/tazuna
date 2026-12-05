//// Payments: charges customers at the payment gateway, and refunds them.
////
//// When a `PaymentRequested` event arrives, payments charges the amount. If
//// the order is cancelled, payments refunds a captured charge, including one
//// the gateway captures after the cancellation.

import shop_spec/orders/events as orders_events
import shop_spec/payment_gateway
import shop_spec/payments/commands
import shop_spec/payments/events as payments_events
import shop_spec/payments/queries
import shop_spec/payments/reactions
import shop_spec/payments/state.{type Records}
import tazuna.{type Scope, type Service}
import tazuna/table

pub fn service() -> Service(Records) {
  tazuna.service(
    name: "payments",
    initial: state.Records(payments: table.new()),
    apply: state.apply,
    declarations: [
      tazuna.declare_command(commands.start_charge()),
      tazuna.declare_command(commands.start_refund()),
      tazuna.declare_query(queries.payment_status()),
      tazuna.declare_source(payments_events.payment_events()),
    ],
    subscriptions: [
      tazuna.subscribe(to: orders_events.order_events(), wrap: state.OrderNews),
    ],
    machines: [],
    reactions: [reactions.payment_processing()],
    invariants: state.invariants,
    responses: [],
    cascade: 1,
    scenarios: [],
  )
}

pub fn scope() -> Scope {
  tazuna.scope(
    service: service(),
    bounds: tazuna.bounds(at_most: 2, except: [
      tazuna.bound(
        of: tazuna.table_field(fn(records: Records) { records.payments }),
        at_most: 2,
      ),
    ]),
    explore: tazuna.explore(
      depth: 6,
      states: 10_000,
      items_at_most: 2,
      waits: [],
      values: [
        tazuna.values(of: tazuna.query_input(queries.payment_status()), try: [
          tazuna.outside_ids(1),
        ]),
        tazuna.values(
          of: tazuna.source_input(orders_events.order_events()),
          try: [
            tazuna.ints([0, 1]),
            tazuna.outside_ids(2),
          ],
        ),
        tazuna.values(
          of: tazuna.external_command_input(payment_gateway.charge()),
          try: [tazuna.strings(["", "T-1"])],
        ),
      ],
    ),
    search: tazuna.search(steps: 3),
  )
}

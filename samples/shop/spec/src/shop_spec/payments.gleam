//// Payments: charges customers at the payment gateway, and refunds them.
////
//// When a `PaymentDue` event arrives, payments charges the amount. If the
//// order is cancelled, payments refunds a captured charge, including one
//// the gateway captures after the cancellation.

import shop_spec/events
import shop_spec/payment_gateway
import shop_spec/payments/commands
import shop_spec/payments/reactions
import shop_spec/payments/state.{type Records, OrderNews, Records}
import tazuna
import tazuna/table

pub fn service() -> tazuna.Service(Records) {
  tazuna.service(
    name: "payments",
    init: Records(payments: table.new()),
    apply: state.apply,
    subscribes: [tazuna.subscribe(to: events.order_events(), wrap: OrderNews)],
    declares: [
      tazuna.declare_command(commands.start_charge()),
      tazuna.declare_command(commands.start_refund()),
      tazuna.declare_query(commands.payment_status()),
      tazuna.declare_source(events.payment_events()),
    ],
    machines: [],
    reactions: [reactions.gateway()],
    invariants: state.invariants,
    responses: [],
    cascade: 1,
    scenarios: [],
  )
}

pub fn scope() -> tazuna.Scope {
  tazuna.scope(
    service: service(),
    tables: [
      tazuna.table_bound(
        table: fn(records: Records) { records.payments },
        at_most: 2,
      ),
    ],
    others_at_most: 2,
    steps: 3,
    explore_depth: 6,
    explore_states: 10_000,
    waits: [],
    values: [
      tazuna.values(of: tazuna.declare_command(commands.start_charge()), try: [
        tazuna.ints([0, 1]),
      ]),
      tazuna.values(of: tazuna.declare_query(commands.payment_status()), try: [
        tazuna.outside_ids(1),
      ]),
      tazuna.values(of: tazuna.declare_source(events.order_events()), try: [
        tazuna.ints([0, 1]),
        tazuna.outside_ids(2),
      ]),
      tazuna.values(
        of: tazuna.declare_external_command(payment_gateway.charge()),
        try: [tazuna.strings(["", "T-1"])],
      ),
    ],
  )
}

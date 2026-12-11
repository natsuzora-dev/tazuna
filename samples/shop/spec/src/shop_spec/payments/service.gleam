//// The payments service, and the scope prove, explore and search check it in.

import shop_spec/orders
import shop_spec/payment_gateway
import shop_spec/payments
import shop_spec/payments/commands
import shop_spec/payments/queries
import shop_spec/payments/reactions
import shop_spec/payments/state
import tazuna
import tazuna/table

pub fn service() -> tazuna.Service(payments.Data) {
  tazuna.service(
    name: "payments",
    initial: payments.Data(payments: table.new()),
    apply: state.apply,
    declarations: [
      tazuna.declare_command(commands.start_charge()),
      tazuna.declare_command(commands.start_refund()),
      tazuna.declare_query(queries.payment_status()),
      tazuna.declare_topic(payments.payment_events()),
    ],
    subscriptions: [
      tazuna.subscribe(to: orders.order_events(), wrap: state.OrderNews),
    ],
    machines: [],
    reactions: [reactions.payment_processing()],
    invariants: state.invariants(),
    deadlines: [],
    cascade_limit: 1,
  )
}

pub fn scope() -> tazuna.Scope {
  tazuna.scope(
    service: service(),
    bounds: tazuna.bounds(max_items: 2, except: [
      tazuna.bound(
        of: tazuna.table_field(fn(data: payments.Data) { data.payments }),
        max_items: 2,
      ),
    ]),
    explore: tazuna.explore(
      max_depth: 6,
      max_states: 10_000,
      items_at_most: 2,
      advances: [],
      values: [
        tazuna.values(
          of: tazuna.query_input(queries.payment_status()),
          ints: [],
          strings: [],
          dates: [],
          outside_ids: 1,
        ),
        tazuna.values(
          of: tazuna.topic_input(orders.order_events()),
          ints: [0, 1],
          strings: ["MUG"],
          dates: [],
          outside_ids: 2,
        ),
        tazuna.values(
          of: tazuna.external_command_input(payment_gateway.charge()),
          ints: [],
          strings: ["", "T-1"],
          dates: [],
          outside_ids: 0,
        ),
      ],
    ),
    search: tazuna.search(max_steps: 3),
  )
}

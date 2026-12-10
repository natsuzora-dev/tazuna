//// The payments service, and the scope prove, explore and search check it in.

import shop_spec/orders
import shop_spec/payment_gateway
import shop_spec/payments.{type Records}
import shop_spec/payments/commands
import shop_spec/payments/queries
import shop_spec/payments/reactions
import shop_spec/payments/state
import tazuna.{type Scope, type Service}
import tazuna/table

pub fn service() -> Service(Records) {
  tazuna.service(
    name: "payments",
    initial: payments.Records(payments: table.new()),
    apply: state.apply,
    declarations: [
      tazuna.declare_command(commands.start_charge()),
      tazuna.declare_command(commands.start_refund()),
      tazuna.declare_query(queries.payment_status()),
      tazuna.declare_source(payments.payment_events()),
    ],
    subscriptions: [
      tazuna.subscribe(to: orders.order_events(), wrap: state.OrderNews),
    ],
    machines: [],
    reactions: [reactions.payment_processing()],
    invariants: state.invariants(),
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
        tazuna.values(
          of: tazuna.query_input(queries.payment_status()),
          ints: [],
          strings: [],
          dates: [],
          outside_ids: 1,
        ),
        tazuna.values(
          of: tazuna.source_input(orders.order_events()),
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
    search: tazuna.search(steps: 3),
  )
}

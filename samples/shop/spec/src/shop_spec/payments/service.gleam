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
      tazuna.declare_own_command(commands.start_charge()),
      tazuna.declare_own_command(commands.start_refund()),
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
    bounds: tazuna.bounds(max_items: 2, except: []),
    explore: tazuna.explore(
      max_depth: 6,
      max_states: 10_000,
      advances: [],
      values: tazuna.values(
        ints: [0, 1],
        strings: ["MUG"],
        dates: [],
        outside_ids: 2,
      ),
      except: [
        tazuna.values_for(
          of: tazuna.external_command_input(payment_gateway.charge()),
          values: tazuna.values(
            ints: [],
            strings: ["", "T-1"],
            dates: [],
            outside_ids: 0,
          ),
        ),
      ],
    ),
    search: tazuna.search(max_steps: 3),
  )
}

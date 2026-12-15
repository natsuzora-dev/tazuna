//// The payments service, and the scope prove, explore and search check it in.

import shop/orders
import shop/payment_gateway
import shop/payments
import shop/payments/commands
import shop/payments/machines
import shop/payments/queries
import shop/payments/reactions
import shop/payments/state
import tazuna
import tazuna/table

pub fn service() -> tazuna.Service(payments.Data) {
  tazuna.service(
    name: "payments",
    initial: payments.Data(payments: table.new(), disputes: table.new()),
    apply: state.apply,
    declarations: [
      tazuna.declare_command(commands.retry_payment()),
      tazuna.declare_command(commands.retry_refund()),
      tazuna.declare_command(commands.record_manual_refund()),
      tazuna.declare_command(commands.contest_dispute()),
      tazuna.declare_command(commands.concede_dispute()),
      tazuna.declare_own_command(commands.start_charge()),
      tazuna.declare_own_command(commands.start_refund()),
      tazuna.declare_own_command(commands.start_partial_refund()),
      tazuna.declare_own_command(commands.void_charge()),
      tazuna.declare_own_command(commands.open_dispute()),
      tazuna.declare_own_command(commands.expire_dispute()),
      tazuna.declare_query(queries.payment_status()),
      tazuna.declare_query(queries.refundable_amount()),
      tazuna.declare_query(queries.dispute_status()),
      tazuna.declare_topic(payments.payment_events()),
      tazuna.declare_topic(payments.refund_events()),
    ],
    subscriptions: [
      tazuna.subscribe(to: orders.order_events(), wrap: state.OrderNews),
      tazuna.subscribe(
        to: orders.after_sale_events(),
        wrap: state.AfterSaleNews,
      ),
      tazuna.subscribe(
        to: payment_gateway.dispute_events(),
        wrap: state.DisputeNews,
      ),
    ],
    machines: [machines.payment_flow()],
    reactions: [reactions.payment_processing()],
    invariants: state.invariants(),
    deadlines: [],
    cascade_limit: 2,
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
        strings: ["T-1"],
        dates: [],
        outside_ids: 1,
      ),
      except: [],
    ),
    search: tazuna.search(max_steps: 4),
  )
}

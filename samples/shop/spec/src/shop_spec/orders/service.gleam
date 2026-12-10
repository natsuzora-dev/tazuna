//// The orders service, and the scope prove, explore and search check it in.

import shop_spec/inventory
import shop_spec/orders.{type Records}
import shop_spec/orders/commands
import shop_spec/orders/machines
import shop_spec/orders/queries
import shop_spec/orders/reactions
import shop_spec/orders/responses
import shop_spec/orders/scenarios
import shop_spec/orders/state
import shop_spec/payments
import tazuna.{type Scope, type Service}
import tazuna/table

pub fn service() -> Service(Records) {
  tazuna.service(
    name: "orders",
    initial: orders.Records(orders: table.new(), prices: table.new()),
    apply: state.apply,
    declarations: [
      tazuna.declare_command(commands.set_price()),
      tazuna.declare_command(commands.place_order()),
      tazuna.declare_command(commands.cancel_order()),
      tazuna.declare_command(commands.request_payment()),
      tazuna.declare_command(commands.confirm_order()),
      tazuna.declare_command(commands.cancel_order_for_reason()),
      tazuna.declare_query(queries.order_status()),
      tazuna.declare_source(orders.order_events()),
    ],
    subscriptions: [
      tazuna.subscribe(to: inventory.stock_events(), wrap: state.StockNews),
      tazuna.subscribe(to: payments.payment_events(), wrap: state.PaymentNews),
    ],
    machines: [tazuna.any_machine(machines.payment_deadline())],
    reactions: [reactions.checkout()],
    invariants: state.invariants(),
    responses: [
      responses.a_placed_order_is_confirmed_or_cancelled_in_time(),
    ],
    cascade: 1,
    scenarios: [
      scenarios.a_paid_order_is_confirmed(),
      scenarios.an_unpaid_order_is_cancelled(),
    ],
  )
}

pub fn scope() -> Scope {
  tazuna.scope(
    service: service(),
    bounds: tazuna.bounds(at_most: 2, except: [
      tazuna.bound(
        of: tazuna.table_field(fn(records: Records) { records.orders }),
        at_most: 3,
      ),
      tazuna.bound(
        of: tazuna.table_field(fn(records: Records) { records.prices }),
        at_most: 2,
      ),
    ]),
    explore: tazuna.explore(
      depth: 6,
      states: 20_000,
      items_at_most: 2,
      waits: [],
      values: [
        tazuna.values(
          of: tazuna.command_input(commands.set_price()),
          ints: [],
          strings: ["MUG"],
          dates: [],
          outside_ids: 0,
        ),
        tazuna.values(
          of: tazuna.command_input(commands.place_order()),
          ints: [],
          strings: ["MUG"],
          dates: [],
          outside_ids: 0,
        ),
        tazuna.values(
          of: tazuna.command_input(commands.cancel_order()),
          ints: [],
          strings: [],
          dates: [],
          outside_ids: 1,
        ),
        tazuna.values(
          of: tazuna.query_input(queries.order_status()),
          ints: [],
          strings: [],
          dates: [],
          outside_ids: 1,
        ),
        tazuna.values(
          of: tazuna.source_input(inventory.stock_events()),
          ints: [],
          strings: [],
          dates: [],
          outside_ids: 1,
        ),
        tazuna.values(
          of: tazuna.source_input(payments.payment_events()),
          ints: [],
          strings: [],
          dates: [],
          outside_ids: 1,
        ),
      ],
    ),
    search: tazuna.search(steps: 3),
  )
}

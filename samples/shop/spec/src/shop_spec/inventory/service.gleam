//// The inventory service, and the scope prove, explore and search check it in.

import shop_spec/inventory
import shop_spec/inventory/commands
import shop_spec/inventory/queries
import shop_spec/inventory/reactions
import shop_spec/inventory/state
import shop_spec/orders
import tazuna
import tazuna/table

pub fn service() -> tazuna.Service(inventory.Data) {
  tazuna.service(
    name: "inventory",
    initial: inventory.Data(stock: table.new(), holds: table.new()),
    apply: state.apply,
    declarations: [
      tazuna.declare_command(commands.restock_product()),
      tazuna.declare_command(commands.hold_stock()),
      tazuna.declare_query(queries.stock_level()),
      tazuna.declare_topic(inventory.stock_events()),
    ],
    subscriptions: [
      tazuna.subscribe(to: orders.order_events(), wrap: state.OrderNews),
    ],
    machines: [],
    reactions: [reactions.stock_holding()],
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
        of: tazuna.table_field(fn(data: inventory.Data) { data.stock }),
        max_items: 2,
      ),
      tazuna.bound(
        of: tazuna.table_field(fn(data: inventory.Data) { data.holds }),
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
          of: tazuna.command_input(commands.restock_product()),
          ints: [],
          strings: ["MUG"],
          dates: [],
          outside_ids: 0,
        ),
        tazuna.values(
          of: tazuna.query_input(queries.stock_level()),
          ints: [],
          strings: ["", "MUG"],
          dates: [],
          outside_ids: 0,
        ),
        tazuna.values(
          of: tazuna.topic_input(orders.order_events()),
          ints: [0, 1],
          strings: ["", "MUG"],
          dates: [],
          outside_ids: 2,
        ),
      ],
    ),
    search: tazuna.search(max_steps: 3),
  )
}

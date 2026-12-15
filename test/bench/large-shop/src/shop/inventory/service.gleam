//// The inventory service, and the scope prove, explore and search check it in.

import shop/catalog
import shop/inventory
import shop/inventory/commands
import shop/inventory/machines
import shop/inventory/queries
import shop/inventory/reactions
import shop/inventory/state
import shop/orders
import shop/shipping
import tazuna
import tazuna/table

pub fn service() -> tazuna.Service(inventory.Data) {
  tazuna.service(
    name: "inventory",
    initial: inventory.Data(
      stock: table.new(),
      holds: table.new(),
      reorders: table.new(),
    ),
    apply: state.apply,
    declarations: [
      tazuna.declare_command(commands.restock_product()),
      tazuna.declare_command(commands.count_stock()),
      tazuna.declare_command(commands.write_off_damaged()),
      tazuna.declare_command(commands.set_reorder_policy()),
      tazuna.declare_command(commands.assign_bin()),
      tazuna.declare_command(commands.place_reorder()),
      tazuna.declare_command(commands.receive_reorder()),
      tazuna.declare_command(commands.cancel_reorder()),
      tazuna.declare_own_command(commands.hold_stock()),
      tazuna.declare_own_command(commands.release_hold()),
      tazuna.declare_own_command(commands.sell_held_stock()),
      tazuna.declare_own_command(commands.restock_returned()),
      tazuna.declare_own_command(commands.discontinue_sku()),
      tazuna.declare_own_command(commands.auto_reorder()),
      tazuna.declare_query(queries.stock_level()),
      tazuna.declare_query(queries.stock_item()),
      tazuna.declare_query(queries.held_units()),
      tazuna.declare_query(queries.open_reorders()),
      tazuna.declare_topic(inventory.stock_events()),
      tazuna.declare_topic(inventory.availability_events()),
    ],
    subscriptions: [
      tazuna.subscribe(to: orders.order_events(), wrap: state.OrderNews),
      tazuna.subscribe(to: catalog.product_events(), wrap: state.ProductNews),
      tazuna.subscribe(
        to: shipping.return_parcel_events(),
        wrap: state.ReturnNews,
      ),
    ],
    machines: [machines.reorder_followup()],
    reactions: [reactions.stock_keeping()],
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
      max_depth: 5,
      max_states: 5000,
      advances: [],
      values: tazuna.values(
        ints: [1, 500],
        strings: ["MUG"],
        dates: [],
        outside_ids: 1,
      ),
      except: [],
    ),
    search: tazuna.search(max_steps: 4),
  )
}

//// The catalog service, and the scope prove, explore and search check it in.

import shop/catalog
import shop/catalog/commands
import shop/catalog/queries
import shop/catalog/state
import shop/inventory
import tazuna
import tazuna/table

pub fn service() -> tazuna.Service(catalog.Data) {
  tazuna.service(
    name: "catalog",
    initial: catalog.Data(products: table.new(), categories: table.new()),
    apply: state.apply,
    declarations: [
      tazuna.declare_command(commands.create_product()),
      tazuna.declare_command(commands.rename_product()),
      tazuna.declare_command(commands.set_price()),
      tazuna.declare_command(commands.set_tax_class()),
      tazuna.declare_command(commands.set_weight()),
      tazuna.declare_command(commands.move_to_category()),
      tazuna.declare_command(commands.list_product()),
      tazuna.declare_command(commands.unlist_product()),
      tazuna.declare_command(commands.archive_product()),
      tazuna.declare_command(commands.create_category()),
      tazuna.declare_command(commands.hide_category()),
      tazuna.declare_query(queries.product()),
      tazuna.declare_query(queries.listed_price()),
      tazuna.declare_query(queries.listed_in_category()),
      tazuna.declare_topic(catalog.price_events()),
      tazuna.declare_topic(catalog.product_events()),
    ],
    subscriptions: [
      tazuna.subscribe(
        to: inventory.availability_events(),
        wrap: state.AvailabilityNews,
      ),
    ],
    machines: [],
    reactions: [],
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
        ints: [1500],
        strings: ["MUG", "KITCHEN"],
        dates: [],
        outside_ids: 0,
      ),
      except: [],
    ),
    search: tazuna.search(max_steps: 4),
  )
}

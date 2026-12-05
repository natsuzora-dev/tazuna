//// Inventory: staff restock products, and inventory holds stock for orders.
////
//// When an `OrderPlaced` event arrives, inventory holds every line of the
//// order or none of them. A confirmed order's held stock is sold; a
//// cancelled order's goes back on the shelf.

import shop_spec/inventory/commands
import shop_spec/inventory/events as inventory_events
import shop_spec/inventory/queries
import shop_spec/inventory/reactions
import shop_spec/inventory/state.{type Records}
import shop_spec/orders/events as orders_events
import tazuna.{type Scope, type Service}
import tazuna/table

pub fn service() -> Service(Records) {
  tazuna.service(
    name: "inventory",
    initial: state.Records(stock: table.new(), holds: table.new()),
    apply: state.apply,
    declarations: [
      tazuna.declare_command(commands.restock_product()),
      tazuna.declare_command(commands.hold_stock()),
      tazuna.declare_query(queries.stock_level()),
      tazuna.declare_source(inventory_events.stock_events()),
    ],
    subscriptions: [
      tazuna.subscribe(to: orders_events.order_events(), wrap: state.OrderNews),
    ],
    machines: [],
    reactions: [reactions.stock_holding()],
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
        of: tazuna.table_field(fn(records: Records) { records.stock }),
        at_most: 2,
      ),
      tazuna.bound(
        of: tazuna.table_field(fn(records: Records) { records.holds }),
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
          of: tazuna.command_input(commands.restock_product()),
          try: [
            tazuna.strings(["MUG"]),
          ],
        ),
        tazuna.values(of: tazuna.query_input(queries.stock_level()), try: [
          tazuna.strings(["", "MUG"]),
        ]),
        tazuna.values(
          of: tazuna.source_input(orders_events.order_events()),
          try: [
            tazuna.ints([0, 1]),
            tazuna.strings(["", "MUG"]),
            tazuna.outside_ids(2),
          ],
        ),
      ],
    ),
    search: tazuna.search(steps: 3),
  )
}

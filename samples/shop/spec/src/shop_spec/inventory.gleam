//// Inventory: staff restock products, and inventory holds stock for orders.
////
//// When an `OrderPlaced` event arrives, inventory holds every line of the
//// order or none of them. A confirmed order's held stock is sold; a
//// cancelled order's goes back on the shelf.

import shop_spec/events
import shop_spec/inventory/commands
import shop_spec/inventory/reactions
import shop_spec/inventory/state.{type Records, OrderNews, Records}
import tazuna
import tazuna/table

pub fn service() -> tazuna.Service(Records) {
  tazuna.service(
    name: "inventory",
    initial: Records(stock: table.new(), holds: table.new()),
    apply: state.apply,
    declarations: [
      tazuna.declare_command(commands.restock()),
      tazuna.declare_command(commands.hold()),
      tazuna.declare_query(commands.stock_level()),
      tazuna.declare_source(events.stock_events()),
    ],
    subscriptions: [
      tazuna.subscribe(to: events.order_events(), wrap: OrderNews),
    ],
    machines: [],
    reactions: [reactions.holder()],
    invariants: state.invariants,
    responses: [],
    cascade: 1,
    scenarios: [],
  )
}

pub fn scope() -> tazuna.Scope {
  tazuna.scope(
    service: service(),
    collections_at_most: 2,
    bounds: [
      tazuna.bound(
        of: tazuna.table_field(fn(records: Records) { records.stock }),
        at_most: 2,
      ),
      tazuna.bound(
        of: tazuna.table_field(fn(records: Records) { records.holds }),
        at_most: 2,
      ),
    ],
    explore: tazuna.explore(depth: 6, states: 10_000, waits: [], values: [
      tazuna.values(of: tazuna.command_input(commands.restock()), try: [
        tazuna.strings(["MUG"]),
      ]),
      tazuna.values(of: tazuna.query_input(commands.stock_level()), try: [
        tazuna.strings(["", "MUG"]),
      ]),
      tazuna.values(of: tazuna.source_input(events.order_events()), try: [
        tazuna.ints([0, 1]),
        tazuna.strings(["", "MUG"]),
        tazuna.outside_ids(2),
      ]),
    ]),
    search: tazuna.search(steps: 3),
  )
}

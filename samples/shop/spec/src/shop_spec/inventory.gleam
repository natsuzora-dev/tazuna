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
    init: Records(stock: table.new(), holds: table.new()),
    apply: state.apply,
    subscribes: [tazuna.subscribe(to: events.order_events(), wrap: OrderNews)],
    declares: [
      tazuna.declare_command(commands.restock()),
      tazuna.declare_command(commands.hold()),
      tazuna.declare_query(commands.stock_level()),
      tazuna.declare_source(events.stock_events()),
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
    tables: [
      tazuna.table_bound(
        table: fn(records: Records) { records.stock },
        at_most: 2,
      ),
      tazuna.table_bound(
        table: fn(records: Records) { records.holds },
        at_most: 2,
      ),
    ],
    others_at_most: 2,
    steps: 3,
    explore_depth: 6,
    explore_states: 10_000,
    waits: [],
    values: [
      tazuna.values(of: tazuna.declare_command(commands.restock()), try: [
        tazuna.ints([0, 1]),
        tazuna.strings(["", "MUG"]),
      ]),
      tazuna.values(of: tazuna.declare_query(commands.stock_level()), try: [
        tazuna.strings(["", "MUG"]),
      ]),
      tazuna.values(of: tazuna.declare_source(events.order_events()), try: [
        tazuna.ints([0, 1]),
        tazuna.strings(["", "MUG"]),
        tazuna.outside_ids(2),
      ]),
    ],
  )
}

//// The scope of orders bounds a table of the stock service's data.

import tazuna
import tazuna/table

pub type Orders {
  Orders(open: table.Table(Int, Int))
}

pub type Stock {
  Stock(items: table.Table(Int, Int))
}

pub type Event {
  Opened(key: Int)
}

fn orders() -> tazuna.Service(Orders) {
  tazuna.service(
    name: "orders",
    initial: Orders(open: table.new()),
    apply: fn(ctx: tazuna.ApplyContext(Orders), _e: Event) { ctx.data },
    declarations: [],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade_limit: 1,
  )
}

pub fn scope() -> tazuna.Scope {
  tazuna.scope(
    service: orders(),
    // mismatch
    bounds: tazuna.bounds(max_items: 1, except: [
      tazuna.bound(
        of: tazuna.table_field(fn(s: Stock) { s.items }),
        max_items: 2,
      ),
    ]),
    explore: tazuna.explore(
      max_depth: 1,
      max_states: 10,
      items_at_most: 1,
      advances: [],
      values: [],
    ),
    search: tazuna.search(max_steps: 1),
  )
}

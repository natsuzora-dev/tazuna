//// The scope of orders bounds a table of the stock service's records.

import tazuna
import tazuna/table.{type Table}

pub type Orders {
  Orders(open: Table(Int, Int))
}

pub type Stock {
  Stock(items: Table(Int, Int))
}

pub type Event {
  Opened(key: Int)
}

fn orders() -> tazuna.Service(Orders) {
  tazuna.service(
    name: "orders",
    init: Orders(open: table.new()),
    apply: fn(ctx: tazuna.ApplyContext(Orders), _e: Event) { ctx.records },
    subscribes: [],
    declares: [],
    machines: [],
    reactions: [],
    invariants: fn(_r) { [] },
    responses: [],
    cascade: 1,
    scenarios: [],
  )
}

pub fn scope() -> tazuna.Scope {
  tazuna.scope(
    service: orders(),
    // mismatch
    tables: [tazuna.table_bound(table: fn(s: Stock) { s.items }, at_most: 2)],
    others_at_most: 1,
    steps: 1,
    explore_depth: 1,
    explore_states: 10,
    waits: [],
    values: [],
  )
}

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
    initial: Orders(open: table.new()),
    apply: fn(ctx: tazuna.ApplyContext(Orders), _e: Event) { ctx.records },
    declarations: [],
    subscriptions: [],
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
    bounds: tazuna.bounds(at_most: 1, except: [
      tazuna.bound(of: tazuna.table_field(fn(s: Stock) { s.items }), at_most: 2),
    ]),
    explore: tazuna.explore(
      depth: 1,
      states: 10,
      items_at_most: 1,
      waits: [],
      values: [],
    ),
    search: tazuna.search(steps: 1),
  )
}

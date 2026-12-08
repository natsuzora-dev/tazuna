//// The stock service lists a source of the orders service.

import tazuna

pub type Orders {
  Orders(open: Int)
}

pub type Stock {
  Stock(items: Int)
}

pub type Event {
  Restocked(units: Int)
}

fn placed() -> tazuna.Source(Orders, Int) {
  tazuna.source(name: "placed")
}

pub fn stock() -> tazuna.Service(Stock) {
  tazuna.service(
    name: "stock",
    initial: Stock(items: 0),
    apply: fn(ctx: tazuna.ApplyContext(Stock), _event: Event) { ctx.records },
    // mismatch
    declarations: [tazuna.declare_source(placed())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [],
    responses: [],
    cascade: 0,
    scenarios: [],
  )
}

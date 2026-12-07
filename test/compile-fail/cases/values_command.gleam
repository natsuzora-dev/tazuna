//// A value set of the orders service's scope names a command of the stock service.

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

fn restock() -> tazuna.Command(Stock, Event, Nil, Int, Nil, tazuna.OutsideOnly) {
  tazuna.command(
    name: "restock",
    callers: tazuna.outside(Nil, []),
    accepts: fn(_n) { [] },
    decide: fn(_ctx) { Ok([]) },
    ensures: fn(_ctx, _r) { [] },
  )
}

pub fn values() -> tazuna.Values(Orders) {
  // mismatch
  tazuna.values(of: tazuna.command_input(restock()), try: [])
}

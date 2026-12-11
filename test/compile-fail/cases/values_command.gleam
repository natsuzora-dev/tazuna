//// A `values_for` of the orders service's scope names a command of the stock service.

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
    callers: tazuna.outside(Nil, []),
    validates: [],
    decide: fn(_ctx) { Ok([]) },
    ensures: [],
  )
}

pub fn values() -> tazuna.ValuesFor(Orders) {
  // mismatch
  tazuna.values_for(
    of: tazuna.command_input(restock()),
    values: tazuna.values(ints: [], strings: [], dates: [], outside_ids: 0),
  )
}

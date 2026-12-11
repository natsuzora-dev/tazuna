//// A `values_for` names a number, which is no input kind.

import tazuna

pub type Orders {
  Orders(open: Int)
}

pub fn values() -> tazuna.ValuesFor(Orders) {
  tazuna.values_for(
    // mismatch
    of: 3,
    values: tazuna.values(ints: [], strings: [], dates: [], outside_ids: 0),
  )
}

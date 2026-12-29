//// A scope lists a date as the number of its day.

import tazuna

pub fn values() -> List(tazuna.Values) {
  [
    // mismatch
    tazuna.dates([20_000]),
  ]
}

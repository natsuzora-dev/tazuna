//// A length of time as a number, which says no unit.

import tazuna

pub fn late_by() -> tazuna.Delay {
  // mismatch
  tazuna.AtMost(60_000)
}

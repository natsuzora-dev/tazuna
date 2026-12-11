//// The command `add` of this module: `west` defines another of the same name.

import kinds
import tazuna

pub fn add() -> tazuna.Command(
  kinds.Data,
  kinds.Event,
  kinds.Caller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(kinds.User, []),
    validates: [],
    decide: fn(c: tazuna.CommandContext(kinds.Data, kinds.Caller, Int)) {
      Ok([kinds.Added(c.payload)])
    },
    ensures: [],
  )
}

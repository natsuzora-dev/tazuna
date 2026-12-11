//// The command `add` of this module: `east` defines another of the same name.

import kinds
import tazuna

pub fn add() -> tazuna.Command(
  kinds.Records,
  kinds.Event,
  kinds.Caller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(kinds.User, []),
    accepts: [],
    decide: fn(c: tazuna.CommandContext(kinds.Records, kinds.Caller, Int)) {
      Ok([kinds.Added(c.input)])
    },
    ensures: [],
  )
}

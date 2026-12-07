//// An external lists a command of a service whose records, event and caller are all Nil.

import tazuna

fn reset() -> tazuna.Command(Nil, Nil, Nil, Int, Nil, tazuna.OutsideOnly) {
  tazuna.command(
    name: "reset",
    callers: tazuna.outside(Nil, []),
    accepts: fn(_n) { [] },
    decide: fn(_ctx) { Ok([]) },
    ensures: fn(_ctx, _r) { [] },
  )
}

pub fn gateway() -> tazuna.External {
  tazuna.external(
    name: "gateway",
    // mismatch
    declarations: [tazuna.declare_command(reset())],
  )
}

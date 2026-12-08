//// An external lists a command whose records, event and caller are all the external's owner type.

import tazuna

pub type Gateway {
  Gateway
}

fn reset() -> tazuna.Command(
  Gateway,
  Gateway,
  Gateway,
  Int,
  Nil,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "reset",
    callers: tazuna.outside(Gateway, []),
    accepts: [],
    decide: fn(_ctx) { Ok([]) },
    ensures: [],
  )
}

pub fn gateway() -> tazuna.External {
  tazuna.external(
    owner: Gateway,
    name: "gateway",
    // mismatch
    declarations: [tazuna.declare_command(reset())],
  )
}

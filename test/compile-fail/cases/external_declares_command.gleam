//// An external lists a command: an external's list takes only what carries `External`.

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
    name: "gateway",
    // mismatch
    declarations: [tazuna.declare_command(reset())],
  )
}

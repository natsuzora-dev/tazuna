//// An external command names no owner: its input, output and rejection alone.

import tazuna

// arity
fn charge() -> tazuna.ExternalCommand(Int, Nil, Nil) {
  tazuna.external_command(name: "charge")
}

pub fn gateway() -> tazuna.External {
  tazuna.external(owner: Nil, name: "gateway", declarations: [
    tazuna.declare_external_command(charge()),
  ])
}

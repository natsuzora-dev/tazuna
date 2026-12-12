//// The reaction `add` of this module: a service's names are one scope, whatever they name.

import kinds
import tazuna

pub fn add() -> tazuna.Reaction(kinds.Data, kinds.Event) {
  tazuna.reaction(react: fn(_ctx, _event) { [] })
}

import base.{type In}
import tazuna

pub fn spec() -> tazuna.Spec {
  base.alone(base.counts([do_nothing()], [], []))
}

fn do_nothing() -> In {
  tazuna.on_command(
    allows: fn(_ask) { True },
    requires: [],
    events: fn(_data, _ask, _step) { Error(base.Unknown) },
    ensures: [],
  )
}

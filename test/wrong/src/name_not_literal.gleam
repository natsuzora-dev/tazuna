import base.{type Caller, type Data, type In, Counted}
import tazuna.{type Ask, type Step}

pub fn spec() -> tazuna.Spec {
  base.alone(base.counts([count()], [], []))
}

fn count() -> In {
  tazuna.on_command(
    allows: fn(_ask) { True },
    requires: [],
    events: fn(_data: Data, ask: Ask(Caller, String), step: Step) {
      Ok([Counted(tazuna.new_id(step, "count of " <> ask.what), 1)])
    },
    ensures: [],
  )
}

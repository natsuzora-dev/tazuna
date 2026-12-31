import base.{type Caller, type Data, type Event, type In, Counted, Unknown}
import gleam/list
import tazuna.{type Ask, type Id, type Step}

pub fn spec() -> tazuna.Spec {
  base.alone(base.counts([count_all()], [], []))
}

fn count_all() -> In {
  tazuna.on_command(
    allows: fn(_ask) { True },
    requires: [],
    events: fn(_data: Data, ask: Ask(Caller, List(Id)), _step: Step) {
      case ask.what {
        [] -> Error(Unknown)
        [_, ..] -> Ok(each_counted(ask.what))
      }
    },
    ensures: [],
  )
}

fn each_counted(ids: List(Id)) -> List(Event) {
  list.map(ids, Counted(_, 1))
}

import base.{type In, Counted}
import tazuna.{NoLimit}
import topics.{type Count}

pub fn spec() -> tazuna.Spec {
  base.alone(base.counts([hear_big(), hear_small()], [], []))
}

fn hear_big() -> In {
  tazuna.on_message(
    from: topics.counts(),
    late_by: NoLimit,
    events: fn(_data, told: Count, _step) {
      case told.count > 9 {
        True -> [Counted(told.id, told.count)]
        False -> []
      }
    },
  )
}

fn hear_small() -> In {
  tazuna.on_message(
    from: topics.counts(),
    late_by: NoLimit,
    events: fn(_data, told: Count, _step) {
      case told.count > 9 {
        True -> []
        False -> [Counted(told.id, told.count)]
      }
    },
  )
}

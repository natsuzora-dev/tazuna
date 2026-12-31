import base.{type In, Counted}
import tazuna.{AtMost}
import tazuna/duration
import topics.{type Count}

pub fn spec() -> tazuna.Spec {
  base.alone(base.counts([hear()], [], []))
}

fn hear() -> In {
  tazuna.on_message(
    from: topics.counts(),
    late_by: AtMost(duration.seconds(0)),
    events: fn(_data, told: Count, _step) { [Counted(told.id, told.count)] },
  )
}

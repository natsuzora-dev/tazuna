import base.{type In, Counted}
import gleam/option.{Some}
import tazuna.{NoLimit}
import tazuna/duration
import tazuna/instant
import topics.{type Count}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [base.counts([hear()], [], [])], externals: [
    tazuna.external(
      "other",
      inputs: [tazuna.receives(from: topics.replies())],
      outputs: [],
      deadlines: [late_replies_are_answered()],
    ),
  ])
}

fn hear() -> In {
  tazuna.on_message(
    from: topics.counts(),
    late_by: NoLimit,
    events: fn(_data, told: Count, _step) { [Counted(told.id, told.count)] },
  )
}

fn late_replies_are_answered() -> tazuna.Deadline(tazuna.Past) {
  tazuna.deadline(
    after: topics.late_replies(),
    by: fn(_told, at) { Some(instant.add(at, duration.days(1))) },
    done: fn(_told, _past) { False },
  )
}

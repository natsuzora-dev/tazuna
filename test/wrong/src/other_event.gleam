import base.{type Event, Data}
import gleam/option.{Some}
import tazuna.{type Deadline, type OwnPast}
import tazuna/duration
import tazuna/instant
import tazuna/table
import topics.{type Count}

pub fn spec() -> tazuna.Spec {
  base.alone(
    tazuna.service(
      "counts",
      start: Data(counts: table.new()),
      apply: base.apply,
      inputs: [],
      outputs: [],
      always: [],
      deadlines: [],
      own_deadlines: [each_count_is_done(), each_is_done()],
    ),
  )
}

fn each_count_is_done() -> Deadline(OwnPast(Event)) {
  tazuna.deadline(
    after: tazuna.own_events(),
    by: fn(_count: Count, at) { Some(instant.add(at, duration.minutes(1))) },
    done: fn(_count, _own) { True },
  )
}

fn each_is_done() -> Deadline(OwnPast(Event)) {
  tazuna.deadline(
    after: tazuna.own_events(),
    by: fn(_event, at) { Some(instant.add(at, duration.minutes(1))) },
    done: fn(_event, _own) { True },
  )
}

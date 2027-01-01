//// A deadline judged by what only the service knows is given to the others,
//// who could not rest on it.

import gleam/option.{Some}
import tazuna.{type Deadline, type OwnPast}
import tazuna/bag

fn done_at_once() -> Deadline(OwnPast(Int)) {
  tazuna.deadline(
    after: tazuna.own_events(),
    by: fn(_event, at) { Some(at) },
    done: fn(_event, past: OwnPast(Int)) { bag.size(past.events) > 0 },
  )
}

pub fn service() -> tazuna.Service {
  tazuna.service(
    "counter",
    start: 0,
    apply: fn(count, more: Int) { count + more },
    inputs: [],
    outputs: [],
    always: [],
    // mismatch
    deadlines: [done_at_once()],
    own_deadlines: [],
  )
}

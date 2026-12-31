//// Several mistakes in one spec, all told at once: a `let assert` in a helper
//// that an input and a rule call, a rule without a name, a delay below nothing,
//// and a list of events of any length.

import base.{type Always, type Data, type Event, type In, Counted}
import gleam/list
import tazuna.{type Ask, type Id, type OwnPast, AtMost}
import tazuna/bag
import tazuna/duration
import tazuna/table
import topics.{type Count}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [
      base.counts([hear(), hear_reply(), count_all()], [], [
        tazuna.rule(fn(_data, _own) { True }),
        ordered(),
      ]),
    ],
    externals: [],
  )
}

fn hear() -> In {
  tazuna.on_message(
    from: topics.counts(),
    late_by: AtMost(duration.minutes(1)),
    events: fn(_data, told: Count, _step) {
      [Counted(told.id, largest([told.count, 0]))]
    },
  )
}

fn hear_reply() -> In {
  tazuna.on_message(
    from: topics.replies(),
    late_by: AtMost(duration.minutes(-1)),
    events: fn(_data, told: Count, _step) { [Counted(told.id, 0)] },
  )
}

fn count_all() -> In {
  tazuna.on_command(
    allows: fn(_ask) { True },
    requires: [],
    events: fn(_data, ask: Ask(base.Caller, List(Id)), _step) {
      Ok(list.map(ask.what, Counted(_, 1)))
      |> or_refuse
    },
    ensures: [],
  )
}

fn or_refuse(
  events: Result(List(Event), base.Refusal),
) -> Result(List(Event), base.Refusal) {
  events
}

fn ordered() -> Always {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    bag.size(own.events) >= 0
    && table.all(data.counts, fn(_, n) { largest([n, 1]) > 0 })
  })
}

fn largest(of: List(Int)) -> Int {
  let assert Ok(most) = list.reduce(of, fn(a, b) { a + b })
  most
}

import gleam/option.{None}
import layout/counter/data/records.{type Event, type Records, Added}
import tazuna
import tazuna/duration

pub fn invariants() -> List(tazuna.Rule(Records)) {
  [tazuna.rule("under 50", fn(records: Records) { records.total < 50 })]
}

pub fn a_big_add_is_followed_by_a_one() -> tazuna.Response(Records, Event) {
  tazuna.response(
    name: "a big add is followed by a one",
    after: fn(event) {
      case event {
        Added(amount) -> amount > 10
      }
    },
    then: fn(_trigger, event) {
      case event {
        Added(amount) -> amount == 1
      }
    },
    within: duration.milliseconds(5),
    deadline: fn(_records, _trigger) { None },
  )
}

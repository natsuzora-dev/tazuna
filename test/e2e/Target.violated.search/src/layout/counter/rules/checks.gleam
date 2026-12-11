import gleam/option
import layout/counter/data/data
import tazuna
import tazuna/duration

pub fn invariants() -> List(tazuna.Rule(data.Data)) {
  [tazuna.rule("under 50", fn(data: data.Data) { data.total < 50 })]
}

pub fn a_big_add_is_followed_by_a_one() -> tazuna.Deadline(
  data.Data,
  data.Event,
) {
  tazuna.deadline(
    name: "a big add is followed by a one",
    after: fn(event) {
      case event {
        data.Added(amount) -> amount > 10
      }
    },
    then: fn(_trigger, event) {
      case event {
        data.Added(amount) -> amount == 1
      }
    },
    within: duration.milliseconds(5),
    at: fn(_data, _trigger) { option.None },
  )
}

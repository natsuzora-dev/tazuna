import gleam/option
import layout/counter/data/records
import tazuna
import tazuna/duration

pub fn invariants() -> List(tazuna.Rule(records.Records)) {
  [tazuna.rule("under 50", fn(records: records.Records) { records.total < 50 })]
}

pub fn a_big_add_is_followed_by_a_one() -> tazuna.Deadline(
  records.Records,
  records.Event,
) {
  tazuna.deadline(
    name: "a big add is followed by a one",
    after: fn(event) {
      case event {
        records.Added(amount) -> amount > 10
      }
    },
    then: fn(_trigger, event) {
      case event {
        records.Added(amount) -> amount == 1
      }
    },
    within: duration.milliseconds(5),
    at: fn(_records, _trigger) { option.None },
  )
}

import tazuna.{type Step}
import topics.{type Count, Count}

pub type Data {
  Data(last: Step)
  Nothing
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [
      tazuna.service(
        "keeps",
        start: Nothing,
        apply: fn(_data, step: Step) { Data(step) },
        inputs: [count()],
        outputs: [],
        always: [],
        deadlines: [],
        own_deadlines: [],
      ),
    ],
    externals: [],
  )
}

fn count() -> tazuna.Input(Data, Step) {
  tazuna.on_message(
    from: topics.counts(),
    late_by: tazuna.NoLimit,
    events: fn(_data, message: Count, step: Step) {
      let Count(count:, ..) = message
      case count > 0 {
        True -> [step]
        False -> []
      }
    },
  )
}

import base
import tazuna
import topics.{type Count}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [base.counts([], [], [])], externals: [
    tazuna.external(
      "other",
      inputs: [tazuna.receives(from: named("counts"))],
      outputs: [],
      deadlines: [],
    ),
  ])
}

fn named(_name: String) -> tazuna.Topic(Count) {
  tazuna.topic()
}

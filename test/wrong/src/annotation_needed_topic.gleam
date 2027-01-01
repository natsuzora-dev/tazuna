import base
import tazuna

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [base.counts([], [], [])], externals: [
    tazuna.external(
      "other",
      inputs: [tazuna.receives(from: news())],
      outputs: [],
      deadlines: [],
    ),
  ])
}

fn news() {
  tazuna.topic()
}

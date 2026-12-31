import base.{type Always, type Data, type Event}
import tazuna.{type OwnPast}
import tazuna/bag
import topics

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [base.counts([], [], [none_heard()])], externals: [
    tazuna.external(
      "reader",
      inputs: [tazuna.receives(from: topics.counts())],
      outputs: [],
      deadlines: [],
    ),
    tazuna.external(
      "other",
      inputs: [],
      outputs: [tazuna.sends(to: topics.counts(), promises: [])],
      deadlines: [],
    ),
  ])
}

fn none_heard() -> Always {
  tazuna.rule(fn(_data: Data, own: OwnPast(Event)) {
    bag.size(tazuna.heard(own, topics.counts())) == 0
  })
}

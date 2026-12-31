import base.{type Event, type Out, Counted, Forgotten}
import tazuna
import tazuna/bag
import topics.{Count}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [base.counts([], [tell()], [])], externals: [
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

fn tell() -> Out {
  tazuna.send(
    to: topics.counts(),
    messages: fn(event: Event) {
      bag.from_list(case event {
        Counted(id:, count:) -> [Count(id:, count:)]
        Forgotten(..) -> []
      })
    },
    promises: [],
  )
}

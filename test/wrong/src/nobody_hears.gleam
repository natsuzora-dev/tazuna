import base.{type Out, Counted}
import tazuna
import tazuna/bag
import topics.{Count}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [base.counts([], [tell()], [])], externals: [
    tazuna.external(
      "other",
      inputs: [],
      outputs: [tazuna.sends(to: topics.replies(), promises: [])],
      deadlines: [],
    ),
  ])
}

fn tell() -> Out {
  tazuna.send(
    to: topics.counts(),
    messages: fn(event) {
      case event {
        Counted(id:, count:) -> bag.from_list([Count(id:, count:)])
        _ -> bag.from_list([])
      }
    },
    promises: [],
  )
}

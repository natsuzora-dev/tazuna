//// An external hears a topic as a service does: nobody knows what it then does,
//// so its list takes only what `receives` gives.

import tazuna.{type Topic, NoLimit}

fn orders() -> Topic(Int) {
  tazuna.topic()
}

pub fn company() -> tazuna.External {
  tazuna.external(
    "company",
    // mismatch
    inputs: [tazuna.on_message(from: orders(), late_by: NoLimit, events:)],
    outputs: [],
    deadlines: [],
  )
}

fn events(_data: Nil, _order: Int, _step: tazuna.Step) -> List(Nil) {
  []
}

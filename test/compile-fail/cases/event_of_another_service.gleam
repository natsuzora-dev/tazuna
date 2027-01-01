//// An input gives events that `apply` of its service does not know.

import tazuna.{type Input}

pub type Opened {
  Opened
}

fn open() -> Input(Int, Opened) {
  tazuna.on_command(
    allows: fn(_ask) { True },
    requires: [],
    events: fn(_data, _ask: tazuna.Ask(Nil, Nil), _step) -> Result(
      List(Opened),
      Nil,
    ) {
      Ok([Opened])
    },
    ensures: [],
  )
}

pub fn service() -> tazuna.Service {
  tazuna.service(
    "counter",
    start: 0,
    apply: fn(count, more: Int) { count + more },
    // mismatch
    inputs: [open()],
    outputs: [],
    always: [],
    deadlines: [],
    own_deadlines: [],
  )
}

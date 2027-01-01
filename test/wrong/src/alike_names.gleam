//// Two events that differ only in small and large letters.

import base
import tazuna.{type Id}

pub type Event {
  PaidOut(id: Id)
  Paidout(id: Id)
}

pub fn spec() -> tazuna.Spec {
  base.alone(
    tazuna.service(
      "payments",
      start: 0,
      apply: fn(data: Int, _event: Event) { data + 1 },
      inputs: [],
      outputs: [],
      always: [],
      deadlines: [],
      own_deadlines: [],
    ),
  )
}

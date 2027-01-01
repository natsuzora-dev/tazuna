//// A small service with nothing wrong, but for what it is given.

import tazuna.{type Id, type Input, type Output, type OwnPast, type Rule}
import tazuna/table.{type Table}
import topics

pub type Data {
  Data(counts: Table(Id, Int))
}

pub type Event {
  Counted(id: Id, count: Int)
  Forgotten(id: Id)
}

pub type Caller {
  User
}

pub type Refusal {
  Unknown
}

pub type Always =
  Rule(fn(Data, OwnPast(Event)) -> Bool)

pub type In =
  Input(Data, Event)

pub type Out =
  Output(Data, Event)

pub fn alone(service: tazuna.Service) -> tazuna.Spec {
  tazuna.spec(services: [service], externals: [])
}

pub fn apply(data: Data, event: Event) -> Data {
  case event {
    Counted(id:, count:) -> Data(table.insert(data.counts, id, count))
    Forgotten(id:) -> Data(table.delete(data.counts, id))
  }
}

pub fn counts(
  inputs: List(In),
  outputs: List(Out),
  always: List(Always),
) -> tazuna.Service {
  tazuna.service(
    "counts",
    start: Data(counts: table.new()),
    apply:,
    inputs:,
    outputs:,
    always:,
    deadlines: [],
    own_deadlines: [],
  )
}

pub fn ruled(rule: Always) -> tazuna.Spec {
  alone(counts([], [], [rule]))
}

/// The service, and someone outside who sends it counts.
pub fn told(service: tazuna.Service) -> tazuna.Spec {
  tazuna.spec(services: [service], externals: [
    tazuna.external(
      "other",
      inputs: [],
      outputs: [tazuna.sends(to: topics.counts(), promises: [])],
      deadlines: [],
    ),
  ])
}

//// Many steps of one kind: a gate counts who is inside, and only the
//// thirteenth in a row is one too many.

import tazuna.{type Ask, type Input, type OwnPast, type Rule}

pub type Data {
  Data(inside: Int)
}

pub type Event {
  Entered
  Left
}

pub type Caller {
  Gate
}

pub type Refusal {
  Full
  Empty
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [
      tazuna.service(
        "gate",
        start: Data(inside: 0),
        apply: fn(data: Data, event: Event) {
          case event {
            Entered -> Data(data.inside + 1)
            Left -> Data(data.inside - 1)
          }
        },
        inputs: [enter(), leave()],
        outputs: [],
        always: [no_more_than_twelve()],
        deadlines: [],
        own_deadlines: [],
      ),
    ],
    externals: [],
  )
}

pub fn small() -> tazuna.Model {
  tazuna.model(at_most: 3, except: [], values: [])
}

fn enter() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(_ask: Ask(Caller, Nil)) { True },
    requires: [],
    events: fn(data: Data, _ask, _step) {
      case data.inside < 12 {
        True -> Ok([Entered])
        False -> Error(Full)
      }
    },
    ensures: [],
  )
}

fn leave() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(_ask: Ask(Caller, Nil)) { True },
    requires: [],
    events: fn(data: Data, _ask, _step) {
      case data.inside > 0 {
        True -> Ok([Left])
        False -> Error(Empty)
      }
    },
    ensures: [],
  )
}

fn no_more_than_twelve() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) { data.inside <= 12 })
}

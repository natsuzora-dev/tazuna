//// Whether three cubes can add up to 114, nobody knows.

import tazuna.{type Ask, type Input, type OwnPast, type Rule}

pub type Data {
  Data(a: Int, b: Int, c: Int)
}

pub type Event {
  Chosen(a: Int, b: Int, c: Int)
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [
      tazuna.service(
        "cubes",
        start: Data(0, 0, 0),
        apply: fn(_data: Data, event: Event) { Data(event.a, event.b, event.c) },
        inputs: [choose()],
        outputs: [],
        always: [three_cubes_are_never_114()],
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

fn choose() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(_ask: Ask(Caller, #(Int, Int, Int))) { True },
    requires: [],
    events: fn(_data, ask, _step) {
      Ok([Chosen(ask.what.0, ask.what.1, ask.what.2)]) |> refused_never
    },
    ensures: [],
  )
}

fn refused_never(events: Result(List(Event), Nil)) -> Result(List(Event), Nil) {
  events
}

fn three_cubes_are_never_114() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(d: Data, _own) {
    d.a * d.a * d.a + d.b * d.b * d.b + d.c * d.c * d.c != 114
  })
}

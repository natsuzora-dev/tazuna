//// A service that doubles its own text and squares its own number, and a model that asks for a billion outside ids.
//// Neither uses up the machine's memory: a run goes on from no state that holds a number past 2^53 or a text past
//// 10,000 characters, and only the ids that are drawn are made.

import tazuna

pub type Data {
  Data(text: String, number: Int, by: List(tazuna.Id))
}

pub type Event {
  Grown(by: tazuna.Id)
}

/// No run reaches the text it is for, so explore walks for as many turns as it ever does.
pub type Odd {
  Odd
}

pub type Caller {
  User
}

fn grow() -> tazuna.Command(Data, Event, Caller, tazuna.Id, Odd) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(c: tazuna.CommandContext(Data, Caller, tazuna.Id)) {
      case c.data.text == "odd" {
        True -> Error(Odd)
        False -> Ok([Grown(c.payload)])
      }
    },
    ensures: [],
  )
}

fn garden() -> tazuna.Service(Data) {
  tazuna.service(
    name: "garden",
    initial: Data(text: "ab", number: 3, by: []),
    apply: fn(ctx: tazuna.ApplyContext(Data), e: Event) {
      let d = ctx.data
      Data(text: d.text <> d.text, number: d.number * d.number, by: [e.by])
    },
    declarations: [tazuna.declare_command(grow())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade_limit: 1,
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(garden())], externals: [])
}

pub fn model() -> tazuna.Model {
  tazuna.model([
    tazuna.scope(
      service: garden(),
      bounds: tazuna.bounds(max_items: 1, except: []),
      values: [tazuna.outside_ids(1_000_000_000)],
    ),
  ])
}

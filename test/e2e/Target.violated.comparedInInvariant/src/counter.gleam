//// The README's counter without its rule that the amount is positive. The model lists no values, and explore finds the
//// amount that breaks the invariant from the number the invariant compares with.

import tazuna

pub type Data {
  Data(count: Int)
}

pub type Event {
  Added(amount: Int)
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [])
}

pub fn model() -> tazuna.Model {
  tazuna.model([
    tazuna.scope(
      service: counter(),
      bounds: tazuna.bounds(max_items: 1, except: []),
      values: [],
    ),
  ])
}

fn counter() -> tazuna.Service(Data) {
  tazuna.service(
    name: "counter",
    initial: Data(count: 0),
    apply: fn(ctx: tazuna.ApplyContext(Data), event) {
      case event {
        Added(amount) -> Data(count: ctx.data.count + amount)
      }
    },
    declarations: [tazuna.declare_command(add())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [
      tazuna.rule("the_count_is_never_negative", fn(data: Data) {
        data.count >= 0
      }),
    ],
    deadlines: [],
    cascade_limit: 1,
  )
}

fn add() -> tazuna.Command(Data, Event, Caller, Int, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, Int)) {
      Ok([Added(ctx.payload)])
    },
    ensures: [],
  )
}

import tazuna

pub type Data {
  Data(sum: Int)
}

pub type Event {
  Measured(sum: Int)
}

pub type Caller {
  User
}

pub type Edges {
  Edges(a: Int, b: Int, c: Int)
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(cubes())], externals: [])
}

pub fn model() -> tazuna.Model {
  tazuna.model([
    tazuna.scope(
      service: cubes(),
      bounds: tazuna.bounds(max_items: 1, except: []),
      values: [],
    ),
  ])
}

fn cubes() -> tazuna.Service(Data) {
  tazuna.service(
    name: "cubes",
    initial: Data(sum: 0),
    apply: fn(_ctx: tazuna.ApplyContext(Data), event: Event) {
      Data(sum: event.sum)
    },
    declarations: [tazuna.declare_command(measure())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade_limit: 1,
  )
}

fn measure() -> tazuna.Command(Data, Event, Caller, Edges, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [
      tazuna.rule("positive", fn(e: Edges) { e.a > 0 && e.b > 0 && e.c > 0 }),
    ],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, Edges)) {
      let Edges(a, b, _) = ctx.payload
      Ok([Measured(a * a * a + b * b * b)])
    },
    ensures: [
      // True of every input, and z3 does not find that out.
      tazuna.rule("no_cube", fn(after: tazuna.After(Data, Caller, Edges)) {
        let c = after.ctx.payload.c
        after.data.sum != c * c * c
      }),
    ],
  )
}

import tazuna

pub type Data {
  Data(a: Int, b: Int, c: Int)
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(cubes())], externals: [])
}

/// z3 works for seconds on `no_cube_sum`, Fermat's last theorem for cubes, so
/// the check finds it running.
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
    initial: Data(a: 1, b: 1, c: 1),
    apply: fn(_ctx: tazuna.ApplyContext(Data), event: Data) { event },
    declarations: [tazuna.declare_command(set())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [
      tazuna.rule("no_cube_sum", fn(data: Data) {
        data.a * data.a * data.a + data.b * data.b * data.b
        != data.c * data.c * data.c
      }),
    ],
    deadlines: [],
    cascade_limit: 1,
  )
}

fn set() -> tazuna.Command(Data, Data, Caller, Data, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [
      tazuna.rule("positive", fn(x: Data) { x.a > 0 && x.b > 0 && x.c > 0 }),
    ],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, Data)) {
      Ok([ctx.payload])
    },
    ensures: [],
  )
}

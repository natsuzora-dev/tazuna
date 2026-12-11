import tazuna

pub type Data {
  Data(n: Int)
}

pub type Event {
  Labelled(tag: Int)
}

pub type Caller {
  User
}

fn apply(ctx: tazuna.ApplyContext(Data), e: Event) -> Data {
  let r = ctx.data
  case e {
    Labelled(_) -> Data(n: r.n + 1)
  }
}

fn label() -> tazuna.Command(
  Data,
  Event,
  Caller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(c: tazuna.CommandContext(Data, Caller, Int)) {
      Ok([Labelled(tag: c.payload)])
    },
    ensures: [],
  )
}

fn svc() -> tazuna.Service(Data) {
  tazuna.service(
    name: "tags",
    initial: Data(n: 0),
    apply: apply,
    declarations: [tazuna.declare_command(label())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade_limit: 1,
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(svc())], externals: [])
}

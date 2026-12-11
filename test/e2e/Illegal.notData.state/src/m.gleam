import tazuna

pub type Data {
  Data(rank: fn(Int) -> Int)
}

pub type Event {
  Ranked
}

pub type Caller {
  User
}

fn apply(ctx: tazuna.ApplyContext(Data), _e: Event) -> Data {
  let r = ctx.data
  r
}

fn rank() -> tazuna.Command(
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
    decide: fn(_c: tazuna.CommandContext(Data, Caller, Int)) { Ok([Ranked]) },
    ensures: [],
  )
}

fn tasks(name: String) -> tazuna.Service(Data) {
  tazuna.service(
    name: name,
    initial: Data(rank: fn(n: Int) { n }),
    apply: apply,
    declarations: [tazuna.declare_command(rank())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade_limit: 10,
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(tasks("tasks"))], externals: [])
}

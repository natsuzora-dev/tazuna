import tazuna.{type CommandContext}

pub type Records {
  Records(rank: fn(Int) -> Int)
}

pub type Event {
  Ranked
}

pub type Caller {
  User
}

fn apply(ctx: tazuna.ApplyContext(Records), _e: Event) -> Records {
  let r = ctx.records
  r
}

fn rank() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "rank",
    callers: tazuna.outside(User, []),
    accepts: fn(_n: Int) { [] },
    decide: fn(_c: CommandContext(Records, Caller, Int)) { Ok([Ranked]) },
    ensures: fn(_c, _r) { [] },
  )
}

fn tasks(name: String) -> tazuna.Service(Records) {
  tazuna.service(
    name: name,
    initial: Records(rank: fn(n: Int) { n }),
    apply: apply,
    declarations: [tazuna.declare_command(rank())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: fn(_r) { [] },
    responses: [],
    cascade: 10,
    scenarios: [],
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(tasks("tasks"))], externals: [])
}

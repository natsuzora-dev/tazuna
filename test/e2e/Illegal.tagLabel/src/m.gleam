import tazuna.{type CommandContext}

pub type Records {
  Records(n: Int)
}

pub type Event {
  Labelled(tag: Int)
}

pub type Caller {
  User
}

fn apply(ctx: tazuna.ApplyContext(Records), e: Event) -> Records {
  let r = ctx.records
  case e {
    Labelled(_) -> Records(n: r.n + 1)
  }
}

fn label() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "label",
    callers: tazuna.outside(User, []),
    accepts: fn(_n: Int) { [] },
    decide: fn(c: CommandContext(Records, Caller, Int)) {
      Ok([Labelled(tag: c.input)])
    },
    ensures: fn(_c: CommandContext(Records, Caller, Int), _r: Records) { [] },
  )
}

fn svc() -> tazuna.Service(Records) {
  tazuna.service(
    name: "tags",
    initial: Records(n: 0),
    apply: apply,
    declarations: [tazuna.declare_command(label())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: fn(_r: Records) { [] },
    responses: [],
    cascade: 1,
    scenarios: [],
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(svc())], externals: [])
}

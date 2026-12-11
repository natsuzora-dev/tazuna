import tazuna

pub type Records {
  Records(total: Int)
}

pub type Event {
  Added(amount: Int)
}

pub type Caller {
  User
}

fn apply(ctx: tazuna.ApplyContext(Records), e: Event) -> Records {
  let r = ctx.records
  case e {
    Added(n) -> Records(total: r.total + n)
  }
}

fn add() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    accepts: [],
    decide: fn(c: tazuna.CommandContext(Records, Caller, Int)) {
      Ok([Added(c.input)])
    },
    ensures: [],
  )
}

fn counter() -> tazuna.Service(Records) {
  tazuna.service(
    name: "counter",
    initial: Records(total: 0),
    apply: apply,
    declarations: [tazuna.declare_command(add())],
    subscriptions: [
      // No handle: the source is made where it is used, in no function of its own.
      tazuna.subscribe(to: tazuna.source(), wrap: Added),
    ],
    machines: [],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade: 3,
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [])
}

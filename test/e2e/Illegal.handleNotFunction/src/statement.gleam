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

/// No handle: a statement comes before the call, so the call is not the whole body.
fn total() -> tazuna.Query(Records, Caller, Nil, Int, tazuna.OutsideOnly) {
  let bonus = 1
  tazuna.query(
    callers: tazuna.outside(User, []),
    accepts: [],
    resolve: fn(ctx: tazuna.QueryContext(Records, Caller, Nil)) {
      ctx.records.total + bonus
    },
  )
}

fn counter() -> tazuna.Service(Records) {
  tazuna.service(
    name: "counter",
    initial: Records(total: 0),
    apply: apply,
    declarations: [tazuna.declare_command(add()), tazuna.declare_query(total())],
    subscriptions: [],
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

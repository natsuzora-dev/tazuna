import tazuna

pub type Data {
  Data(total: Int, last: tazuna.Id)
}

pub type Event {
  Added(amount: Int, id: tazuna.Id)
}

pub type Caller {
  User
}

fn apply(ctx: tazuna.ApplyContext(Data), e: Event) -> Data {
  let r = ctx.data
  case e {
    Added(n, id) -> Data(total: r.total + n, last: id)
  }
}

fn add() -> tazuna.Command(Data, Event, Caller, Int, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(c: tazuna.CommandContext(Data, Caller, Int)) {
      Ok([Added(c.payload, tazuna.fresh(c.fresh, "entry"))])
    },
    ensures: [],
  )
}

fn add_own() -> tazuna.OwnCommand(Data, Event, Int, tazuna.Never) {
  tazuna.own_command(
    validates: [
      tazuna.rule("positive", fn(n: Int) { n > 0 }),
      tazuna.rule("positive", fn(n: Int) { n < 100 }),
    ],
    decide: fn(c: tazuna.OwnCommandContext(Data, Int)) {
      Ok([Added(c.payload, tazuna.fresh(c.fresh, "entry"))])
    },
    ensures: [
      tazuna.rule("grows", fn(after: tazuna.OwnAfter(Data, Int)) {
        after.data.total > after.ctx.data.total
      }),
      tazuna.rule("grows", fn(after: tazuna.OwnAfter(Data, Int)) {
        after.data.last == tazuna.fresh(after.ctx.fresh, "entry")
        || after.data.last != tazuna.fresh(after.ctx.fresh, "other")
      }),
    ],
  )
}

fn total_own() -> tazuna.OwnQuery(Data, Int, Int) {
  tazuna.own_query(
    validates: [
      tazuna.rule("small", fn(n: Int) { n < 10 }),
      tazuna.rule("small", fn(n: Int) { n < 5 }),
    ],
    resolve: fn(c: tazuna.OwnQueryContext(Data, Int)) {
      c.data.total + c.payload
    },
  )
}

fn counter() -> tazuna.Service(Data) {
  tazuna.service(
    name: "counter",
    initial: Data(total: 0, last: tazuna.outside_id("none")),
    apply: apply,
    declarations: [
      tazuna.declare_command(add()),
      tazuna.declare_own_command(add_own()),
      tazuna.declare_own_query(total_own()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade_limit: 1,
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [])
}

import tazuna.{type CommandContext}

pub type Records {
  Records(total: Int)
}

pub type Event {
  Added(amount: Int)
}

pub type Box {
  Box(n: Int, s: tazuna.AnyService)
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
    name: "add",
    callers: tazuna.outside(User, []),
    accepts: fn(n: Int) { [#("positive", n > 0)] },
    decide: fn(c: CommandContext(Records, Caller, Int)) { Ok([Added(c.input)]) },
    ensures: fn(c: CommandContext(Records, Caller, Int), r: Records) {
      [#("grows", r.total > c.records.total)]
    },
  )
}

fn other() -> tazuna.Service(Records) {
  tazuna.service(
    name: "other",
    initial: Records(total: 0),
    apply: apply,
    declarations: [],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: fn(_r: Records) { [] },
    responses: [],
    cascade: 1,
    scenarios: [],
  )
}

fn probe() -> tazuna.Query(
  Records,
  Caller,
  fn() -> tazuna.AnyService,
  Int,
  tazuna.OutsideOnly,
) {
  tazuna.query(
    name: "probe",
    callers: tazuna.outside(User, []),
    accepts: fn(_n: fn() -> tazuna.AnyService) { [] },
    resolve: fn(_c) { 1 },
  )
}

fn counter() -> tazuna.Service(Records) {
  tazuna.service(
    name: "counter",
    initial: Records(total: 0),
    apply: apply,
    declarations: [tazuna.declare_command(add()), tazuna.declare_query(probe())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: fn(r: Records) { [#("not negative", r.total >= 0)] },
    responses: [],
    cascade: 1,
    scenarios: [],
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [])
}

pub fn model() -> tazuna.Model {
  tazuna.model(resource_limit: 50_000_000, budgets: [], scopes: [
    tazuna.scope(
      service: counter(),
      bounds: tazuna.bounds(at_most: 1, except: []),
      explore: tazuna.explore(
        depth: 0,
        states: 1,
        items_at_most: 1,
        waits: [],
        values: [],
      ),
      search: tazuna.search(steps: 5),
    ),
  ])
}

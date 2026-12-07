import tazuna.{type CommandContext}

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
    name: "add",
    callers: tazuna.outside(User, []),
    accepts: [tazuna.rule("positive", fn(n: Int) { n > 0 })],
    decide: fn(c: CommandContext(Records, Caller, Int)) { Ok([Added(c.input)]) },
    ensures: [
      tazuna.rule("grows", fn(after: tazuna.After(Records, Caller, Int)) {
        after.records.total > after.ctx.records.total
      }),
    ],
  )
}

fn counter() -> tazuna.Service(Records) {
  tazuna.service(
    name: "counter",
    initial: Records(total: 0),
    apply: apply,
    declarations: [tazuna.declare_command(add())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [tazuna.rule("not negative", fn(r: Records) { r.total >= 0 })],
    responses: [],
    cascade: 1,
    scenarios: [],
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [])
}

pub fn model() -> tazuna.Model {
  tazuna.model(
    resource_limit: 50_000_000,
    budgets: [tazuna.tries(at_most: 1)],
    scopes: [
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
    ],
  )
}

pub fn no_tries() -> tazuna.Model {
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

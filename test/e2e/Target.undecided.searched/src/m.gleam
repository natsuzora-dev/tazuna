import tazuna.{type CommandContext}

pub type Records {
  Records(count: Int)
}

pub type Event {
  Added
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [])
}

pub fn model() -> tazuna.Model {
  // The resource limit is this low so that a cube is left open and splits, so the
  // case runs search's split path and the certificate that covers it.
  // test/determinism/check runs it at the default limit too, where no cube splits,
  // and compares the two.
  tazuna.model(
    resource_limit: 1700,
    tries: 100_000,
    budgets: tazuna.budgets(
      questions: tazuna.at_most(100),
      states: tazuna.no_limit(),
      transitions: tazuna.no_limit(),
    ),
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
        search: tazuna.search(steps: 3),
      ),
    ],
  )
}

fn counter() -> tazuna.Service(Records) {
  tazuna.service(
    name: "counter",
    initial: Records(count: 0),
    apply: apply,
    declarations: [tazuna.declare_command(add())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: invariants(),
    deadlines: [],
    cascade: 1,
    scenarios: [],
  )
}

fn apply(ctx: tazuna.ApplyContext(Records), event: Event) -> Records {
  let records = ctx.records
  case event {
    Added -> Records(count: records.count + 1)
  }
}

fn add() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Nil,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "add",
    callers: tazuna.outside(User, []),
    accepts: [],
    decide: fn(_ctx: CommandContext(Records, Caller, Nil)) { Ok([Added]) },
    ensures: [],
  )
}

fn invariants() -> List(tazuna.Rule(Records)) {
  [tazuna.rule("not seven", fn(records: Records) { records.count != 7 })]
}

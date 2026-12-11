import tazuna

pub type Data {
  Data(total: Int)
}

pub type Event {
  Added(amount: Int)
}

pub type Caller {
  User
}

fn apply(ctx: tazuna.ApplyContext(Data), e: Event) -> Data {
  let r = ctx.data
  case e {
    Added(n) -> Data(total: r.total + n)
  }
}

fn add() -> tazuna.Command(
  Data,
  Event,
  Caller,
  String,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [
      tazuna.rule("by the admin", fn(name: String) {
        tazuna.outside_id(name) == tazuna.outside_id("admin")
      }),
    ],
    decide: fn(_c: tazuna.CommandContext(Data, Caller, String)) {
      Ok([Added(1)])
    },
    ensures: [],
  )
}

fn counter() -> tazuna.Service(Data) {
  tazuna.service(
    name: "counter",
    initial: Data(total: 0),
    apply: apply,
    declarations: [tazuna.declare_command(add())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [
      tazuna.rule("not negative", fn(r: Data) {
        let total = r.total
        total >= 0
      }),
      tazuna.rule("under 100", fn(r: Data) {
        let total = r.total
        total < 100
      }),
    ],
    deadlines: [],
    cascade_limit: 1,
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [])
}

pub fn model() -> tazuna.Model {
  tazuna.model(
    resource_limit: 50_000_000,
    try_limit: 100_000,
    budgets: tazuna.budgets(
      questions: tazuna.no_limit(),
      states: tazuna.no_limit(),
      transitions: tazuna.no_limit(),
    ),
    scopes: [
      tazuna.scope(
        service: counter(),
        bounds: tazuna.bounds(max_items: 1, except: []),
        explore: tazuna.explore(
          max_depth: 0,
          max_states: 1,
          items_at_most: 1,
          advances: [],
          values: [],
        ),
        search: tazuna.search(max_steps: 5),
      ),
    ],
  )
}

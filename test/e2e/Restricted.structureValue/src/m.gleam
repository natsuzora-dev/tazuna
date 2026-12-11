import gleam/option
import tazuna

pub type Data {
  Data(total: Int)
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
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [tazuna.rule("positive", fn(n: Int) { n > 0 })],
    decide: fn(c: tazuna.CommandContext(Data, Caller, Int)) {
      Ok([Added(c.payload)])
    },
    ensures: [
      tazuna.rule("grows", fn(after: tazuna.After(Data, Caller, Int)) {
        after.data.total > after.ctx.data.total
      }),
    ],
  )
}

fn other() -> tazuna.Service(Data) {
  tazuna.service(
    name: "other",
    initial: Data(total: 0),
    apply: apply,
    declarations: [],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade_limit: 1,
  )
}

fn probe() -> tazuna.Query(
  Data,
  Caller,
  fn() -> tazuna.AnyService,
  Int,
  tazuna.OutsideOnly,
) {
  tazuna.query(
    callers: tazuna.outside(User, []),
    validates: [],
    resolve: fn(_c) { 1 },
  )
}

fn counter() -> tazuna.Service(Data) {
  tazuna.service(
    name: "counter",
    initial: Data(total: 0),
    apply: apply,
    declarations: [tazuna.declare_command(add()), tazuna.declare_query(probe())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [tazuna.rule("not_negative", fn(r: Data) { r.total >= 0 })],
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
      questions: option.None,
      states: option.None,
      steps_run: option.None,
    ),
    scopes: [
      tazuna.scope(
        service: counter(),
        bounds: tazuna.bounds(max_items: 1, except: []),
        explore: tazuna.explore(
          max_depth: 0,
          max_states: 1,
          advances: [],
          values: tazuna.values(
            ints: [],
            strings: [],
            dates: [],
            outside_ids: 0,
          ),
          except: [],
        ),
        search: tazuna.search(max_steps: 5),
      ),
    ],
  )
}

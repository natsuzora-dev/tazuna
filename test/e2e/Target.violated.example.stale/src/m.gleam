import gamma
import gleam/option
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

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [tazuna.any_service(beta()), tazuna.any_service(gamma.gamma())],
    externals: [],
  )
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
    scopes: [scope(beta()), scope(gamma.gamma())],
  )
}

fn scope(service: tazuna.Service(data)) -> tazuna.Scope {
  tazuna.scope(
    service: service,
    bounds: tazuna.bounds(max_items: 1, except: []),
    explore: tazuna.explore(
      advances: [],
      values: tazuna.values(ints: [1], strings: [], dates: [], outside_ids: 0),
      except: [],
    ),
    search: tazuna.search(max_steps: 5),
  )
}

/// Its file holds a run that breaks the rule no more.
fn beta() -> tazuna.Service(Data) {
  tazuna.service(
    name: "beta",
    initial: Data(total: 0),
    apply: apply,
    declarations: [tazuna.declare_command(add())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: invariants(),
    deadlines: [],
    cascade_limit: 1,
  )
}

fn apply(ctx: tazuna.ApplyContext(Data), event: Event) -> Data {
  let data = ctx.data
  case event {
    Added(n) -> Data(total: data.total + n)
  }
}

fn add() -> tazuna.Command(Data, Event, Caller, Int, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [tazuna.rule("positive", fn(n: Int) { n > 0 })],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, Int)) {
      Ok([Added(ctx.payload)])
    },
    ensures: [],
  )
}

fn invariants() -> List(tazuna.Rule(Data)) {
  [tazuna.rule("under_5", fn(data: Data) { data.total < 5 })]
}

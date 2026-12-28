import gleam/option
import tazuna
import tazuna/bag

pub type Data {
  Data(added: bag.Bag(Int))
}

pub type Event {
  Added(amount: Int)
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(beta())], externals: [])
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
    scopes: [scope(beta())],
  )
}

fn scope(service: tazuna.Service(Data)) -> tazuna.Scope {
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

fn beta() -> tazuna.Service(Data) {
  tazuna.service(
    name: "beta",
    initial: Data(added: bag.from_list([])),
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
    Added(n) -> Data(added: bag.insert(data.added, n))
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
  [tazuna.rule("under_3", fn(data: Data) { bag.size(data.added) < 3 })]
}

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
    services: [tazuna.any_service(counter()), tazuna.any_service(meter())],
    externals: [],
  )
}

pub fn model() -> tazuna.Model {
  tazuna.model(
    resource_limit: 50_000_000,
    try_limit: 100_000,
    budgets: tazuna.budgets(
      questions: option.Some(21),
      states: option.Some(5),
      steps_run: option.Some(12),
    ),
    scopes: [scope(counter(), depth: 2), scope(meter(), depth: 1)],
  )
}

fn scope(service: tazuna.Service(Data), depth depth: Int) -> tazuna.Scope {
  tazuna.scope(
    service: service,
    bounds: tazuna.bounds(max_items: 1, except: []),
    explore: tazuna.explore(
      max_depth: depth,
      max_states: 100,
      advances: [],
      values: tazuna.values(ints: [1], strings: [], dates: [], outside_ids: 0),
      except: [],
    ),
    search: tazuna.search(max_steps: 5),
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
    invariants: invariants(),
    deadlines: [],
    cascade_limit: 1,
  )
}

fn meter() -> tazuna.Service(Data) {
  tazuna.service(
    name: "meter",
    initial: Data(total: 0),
    apply: apply,
    declarations: [tazuna.declare_command(read())],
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
    ensures: [
      tazuna.rule("grows", fn(after: tazuna.After(Data, Caller, Int)) {
        after.data.total > after.ctx.data.total
      }),
    ],
  )
}

fn read() -> tazuna.Command(Data, Event, Caller, Int, tazuna.Never) {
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
  [tazuna.rule("not_negative", fn(data: Data) { data.total >= 0 })]
}

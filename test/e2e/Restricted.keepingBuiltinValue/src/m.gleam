import gleam/option
import tazuna
import tazuna/bag

pub type Data {
  Data(total: Int, log: bag.Bag(Int))
}

pub type Event {
  Added(amount: Int)
}

pub type Caller {
  User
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
        bounds: tazuna.bounds(max_items: 0, except: []),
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
        search: tazuna.search(max_steps: 1),
      ),
    ],
  )
}

fn counter() -> tazuna.Service(Data) {
  tazuna.service(
    name: "counter",
    initial: Data(total: 0, log: bag.from_list([])),
    apply: fn(ctx: tazuna.ApplyContext(Data), event: Event) {
      let Added(n) = event
      Data(total: ctx.data.total + n, log: bag.insert(ctx.data.log, n))
    },
    declarations: [
      tazuna.declare_command(add()),
      tazuna.declare_own_command(add_own()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [
      mk(tazuna.rule),
    ],
    deadlines: [],
    cascade_limit: 3,
  )
}

fn add() -> tazuna.Command(Data, Event, Caller, Int, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [tazuna.rule("positive", fn(n: Int) { n > 0 })],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, Int)) {
      added(ctx.payload)
    },
    ensures: [],
  )
}

/// `add` for the service's own requests: the same payload rule and decision.
fn add_own() -> tazuna.OwnCommand(Data, Event, Int, tazuna.Never) {
  tazuna.own_command(
    validates: [tazuna.rule("positive", fn(n: Int) { n > 0 })],
    decide: fn(ctx: tazuna.OwnCommandContext(Data, Int)) { added(ctx.payload) },
    ensures: [],
  )
}

fn added(amount: Int) -> Result(List(Event), tazuna.Never) {
  Ok([Added(amount)])
}

fn mk(
  f: fn(String, fn(Data) -> Bool) -> tazuna.Rule(Data),
) -> tazuna.Rule(Data) {
  f("not negative", fn(data: Data) { data.total >= 0 })
}

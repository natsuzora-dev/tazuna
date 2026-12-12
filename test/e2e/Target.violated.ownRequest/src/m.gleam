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
          max_depth: 1,
          max_states: 10,
          advances: [],
          values: tazuna.values(
            ints: [1],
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
    initial: Data(total: 0),
    apply: fn(ctx: tazuna.ApplyContext(Data), event: Event) {
      let Added(n) = event
      Data(total: ctx.data.total + n)
    },
    declarations: [
      tazuna.declare_command(add()),
      tazuna.declare_own_command(add_own()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [again()],
    invariants: [],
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

/// Asks `add` again for one less, so adding 1 asks for 0, which `positive`
/// refuses: an invalid own request faults the step.
fn again() -> tazuna.Reaction(Data, Event) {
  tazuna.reaction(react: fn(_ctx: tazuna.ReactionContext(Data), event: Event) {
    let Added(n) = event
    [
      tazuna.request_command(
        command: add_own(),
        payload: n - 1,
        on_response: fn(_response) { [] },
      ),
    ]
  })
}

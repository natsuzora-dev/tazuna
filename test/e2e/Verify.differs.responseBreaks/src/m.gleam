import gleam/option
import tazuna
import tazuna/bag

pub type Data {
  Data(total: Int)
}

pub type Event {
  Added(amount: Int)
  Looked(found: Int)
}

pub type Caller {
  User
}

pub type Phase {
  Idle
  Looking
}

fn lookup() -> tazuna.ExternalQuery(Int, Int) {
  tazuna.external_query(ensures: fn(_payload: Int, found: Int) { found >= 0 })
}

fn apply(ctx: tazuna.ApplyContext(Data), e: Event) -> Data {
  case e {
    Added(n) -> Data(total: ctx.data.total + n)
    Looked(_) -> ctx.data
  }
}

fn add() -> tazuna.Command(Data, Event, Caller, Int, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [tazuna.rule("positive", fn(n: Int) { n > 0 })],
    decide: fn(c: tazuna.CommandContext(Data, Caller, Int)) {
      Ok([Added(c.payload)])
    },
    ensures: [],
  )
}

fn look() -> tazuna.Machine(Data, Event) {
  tazuna.machine(
    instances: fn(r: Data) {
      case r.total > 0 {
        True -> bag.from_list([0])
        False -> bag.from_list([])
      }
    },
    initial: Idle,
    on: fn(c: tazuna.MachineContext(Data, Int, Phase), e: Event) {
      case c.state, e {
        Idle, Added(_) -> tazuna.Enter(Looking)
        _, _ -> tazuna.Stay
      }
    },
    timers: tazuna.no_timers(),
    entry: fn(c: tazuna.MachineContext(Data, Int, Phase)) {
      case c.state {
        Looking -> [
          tazuna.request_external_query(
            query: lookup(),
            payload: c.data.total,
            on_response: fn(found) { [Looked(found)] },
          ),
        ]
        Idle -> []
      }
    },
    invariants: [],
  )
}

fn counter() -> tazuna.Service(Data) {
  tazuna.service(
    name: "counter",
    initial: Data(total: 0),
    apply: apply,
    declarations: [tazuna.declare_command(add())],
    subscriptions: [],
    machines: [look()],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade_limit: 1,
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [
    tazuna.external(name: "registry", declarations: [
      tazuna.declare_external_query(lookup()),
    ]),
  ])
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

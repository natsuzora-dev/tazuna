import gleam/option
import tazuna

pub type Data {
  Data(count: Int)
}

pub type Event {
  Added(amount: Int)
}

pub type Caller {
  User
}

pub type Rejection {
  Full
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [
    tazuna.external(name: "mail", declarations: [
      tazuna.declare_external_command(send()),
    ]),
  ])
}

pub fn model() -> tazuna.Model {
  // The resource limit is this low so that depth 3's cube of `add` is left open and
  // splits into three cubes, each unsat, so the case runs search's split path and the
  // certificate that covers it. The questions line shows the split: at 50_000_000,
  // where no cube splits, the run sends three questions fewer, the cubes the split
  // makes, and prints the same lines otherwise.
  tazuna.model(
    resource_limit: 12_000,
    try_limit: 100_000,
    budgets: tazuna.budgets(
      questions: option.Some(100),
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
        search: tazuna.search(max_steps: 3),
      ),
    ],
  )
}

fn counter() -> tazuna.Service(Data) {
  tazuna.service(
    name: "counter",
    initial: Data(count: 0),
    apply: apply,
    declarations: [tazuna.declare_command(add())],
    subscriptions: [],
    machines: [],
    reactions: [notify()],
    invariants: invariants(),
    deadlines: [],
    cascade_limit: 1,
  )
}

fn apply(ctx: tazuna.ApplyContext(Data), event: Event) -> Data {
  let data = ctx.data
  case event {
    Added(_) -> Data(count: data.count + 1)
  }
}

fn add() -> tazuna.Command(
  Data,
  Event,
  Caller,
  Int,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [tazuna.rule("positive", fn(n: Int) { n > 0 })],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, Int)) {
      use <- tazuna.require(ctx.data.count < 4, Full)
      Ok([Added(ctx.payload)])
    },
    ensures: [
      tazuna.rule("grows", fn(after: tazuna.After(Data, Caller, Int)) {
        after.data.count > after.ctx.data.count
      }),
    ],
  )
}

fn notify() -> tazuna.Reaction(Data, Event) {
  tazuna.reaction(
    name: "notify",
    react: fn(_ctx: tazuna.ReactionContext(Data), event: Event) {
      case event {
        Added(n) -> [
          tazuna.request_external_command(
            command: send(),
            payload: n,
            on_response: fn(_response) { [] },
          ),
        ]
      }
    },
  )
}

fn invariants() -> List(tazuna.Rule(Data)) {
  [tazuna.rule("not_negative", fn(data: Data) { data.count >= 0 })]
}

fn send() -> tazuna.ExternalCommand(Int, Nil, tazuna.Never) {
  tazuna.external_command()
}

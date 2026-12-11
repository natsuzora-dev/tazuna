import gleam/option
import tazuna

pub type Data {
  Data(total: Int)
}

pub type Event {
  Added(amount: Int)
  Noted(amount: Int)
}

pub type Caller {
  User
}

/// Never rejects, as `note` never does, so a response to either has one type.
fn send() -> tazuna.ExternalCommand(Int, Nil, tazuna.Never) {
  tazuna.external_command()
}

fn apply(ctx: tazuna.ApplyContext(Data), e: Event) -> Data {
  case e {
    Added(amount:) -> Data(total: ctx.data.total + amount)
    Noted(_) -> ctx.data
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
    validates: [tazuna.rule("positive", fn(got: Int) { got > 0 })],
    decide: fn(c: tazuna.CommandContext(Data, Caller, Int)) {
      Ok([Added(c.payload)])
    },
    ensures: [],
  )
}

fn note() -> tazuna.Command(
  Data,
  Event,
  Caller,
  Int,
  tazuna.Never,
  tazuna.OwnAllowed,
) {
  tazuna.command(
    callers: tazuna.own(),
    validates: [],
    decide: fn(c: tazuna.CommandContext(Data, Caller, Int)) {
      Ok([Noted(c.payload)])
    },
    ensures: [],
  )
}

/// The response to `send` adds again, so each response starts the reaction's sends anew.
fn notify() -> tazuna.Reaction(Data, Event) {
  tazuna.reaction(
    name: "notify",
    react: fn(_c: tazuna.ReactionContext(Data), e: Event) {
      case e {
        Added(got) -> [
          tazuna.request_external_command(
            command: send(),
            payload: got,
            on_response: fn(_a) { [Added(got)] },
          ),
          tazuna.request_command(
            command: note(),
            payload: got,
            on_response: fn(_a) { [] },
          ),
          tazuna.request_command(
            command: note(),
            payload: got + 1,
            on_response: fn(_a) { [] },
          ),
        ]
        Noted(_) -> []
      }
    },
  )
}

fn counter() -> tazuna.Service(Data) {
  tazuna.service(
    name: "counter",
    initial: Data(total: 0),
    apply: apply,
    declarations: [
      tazuna.declare_command(add()),
      tazuna.declare_command(note()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [notify()],
    invariants: [tazuna.rule("not_negative", fn(r: Data) { r.total >= 0 })],
    deadlines: [],
    cascade_limit: 4,
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [
    tazuna.external(name: "mail", declarations: [
      tazuna.declare_external_command(send()),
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
          max_depth: 1,
          max_states: 50,
          advances: [],
          values: tazuna.values(
            ints: [],
            strings: [],
            dates: [],
            outside_ids: 0,
          ),
          except: [],
        ),
        search: tazuna.search(max_steps: 2),
      ),
    ],
  )
}

import gleam/option
import tazuna

pub type Data {
  Data(total: Int, last: option.Option(Int))
}

pub type Event {
  Added(amount: Int)
  Audited(amount: Int)
}

pub type Caller {
  User
}

/// A declared type with a parameter, which the edits rename.
pub type Pair(a) {
  Pair(left: a, right: a)
}

fn send() -> tazuna.ExternalCommand(Int, Nil, tazuna.Never) {
  tazuna.external_command()
}

fn apply(ctx: tazuna.ApplyContext(Data), e: Event) -> Data {
  let r = ctx.data
  case e {
    Added(amount:) -> Data(..r, total: r.total + amount)
    Audited(got) -> Data(..r, last: option.Some(got))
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
    ensures: [
      tazuna.rule("grows", fn(after: tazuna.After(Data, Caller, Int)) {
        after.data.total > after.ctx.data.total
      }),
    ],
  )
}

fn audit() -> tazuna.Command(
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
      Ok([Audited(c.payload)])
    },
    ensures: [],
  )
}

/// A generic helper written once and used at two types: each use is its own place.
fn audit_noting(got: Int, _note: a) -> tazuna.Request(Event) {
  tazuna.request_command(command: audit(), payload: got, on_response: fn(_a) {
    []
  })
}

fn notify() -> tazuna.Reaction(Data, Event) {
  tazuna.reaction(
    name: "notify",
    react: fn(_c: tazuna.ReactionContext(Data), e: Event) {
      case e {
        Added(got) -> [
          tazuna.request_external_command(
            command: send(),
            payload: got,
            on_response: fn(_a) { [Audited(got)] },
          ),
          tazuna.request_command(
            command: audit(),
            payload: got,
            on_response: fn(_a) { [] },
          ),
          audit_noting(got, Nil),
        ]
        Audited(_) -> []
      }
    },
  )
}

fn recheck() -> tazuna.Reaction(Data, Event) {
  tazuna.reaction(
    name: "recheck",
    react: fn(_c: tazuna.ReactionContext(Data), e: Event) {
      case e {
        Added(got) -> [
          tazuna.request_command(
            command: audit(),
            payload: got,
            on_response: fn(_a) { [Audited(got)] },
          ),
          tazuna.request_command(
            command: audit(),
            payload: got + 1,
            on_response: fn(_a) { [] },
          ),
          audit_noting(got, 0),
        ]
        Audited(got) -> [
          tazuna.request_external_command(
            command: send(),
            payload: got,
            on_response: fn(_a) { [] },
          ),
        ]
      }
    },
  )
}

fn counter() -> tazuna.Service(Data) {
  tazuna.service(
    name: "counter",
    initial: Data(total: 0, last: option.None),
    apply: apply,
    declarations: [
      tazuna.declare_command(add()),
      tazuna.declare_command(audit()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [notify(), recheck()],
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
          max_depth: 2,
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
        search: tazuna.search(max_steps: 3),
      ),
    ],
  )
}

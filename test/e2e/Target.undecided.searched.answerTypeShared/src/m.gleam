import tazuna

pub type Records {
  Records(total: Int)
}

pub type Event {
  Added(amount: Int)
  Noted(amount: Int)
}

pub type Caller {
  User
}

pub type Mail {
  Mail
}

/// Never rejects, as `note` never does, so an answer to either has one type.
fn send() -> tazuna.ExternalCommand(Mail, Int, Nil, tazuna.Never) {
  tazuna.external_command(name: "send")
}

fn apply(ctx: tazuna.ApplyContext(Records), e: Event) -> Records {
  case e {
    Added(amount:) -> Records(total: ctx.records.total + amount)
    Noted(_) -> ctx.records
  }
}

fn add() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "add",
    callers: tazuna.outside(User, []),
    accepts: [tazuna.rule("positive", fn(got: Int) { got > 0 })],
    decide: fn(c: tazuna.CommandContext(Records, Caller, Int)) {
      Ok([Added(c.input)])
    },
    ensures: [],
  )
}

fn note() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Int,
  tazuna.Never,
  tazuna.Sendable,
) {
  tazuna.command(
    name: "note",
    callers: tazuna.own(),
    accepts: [],
    decide: fn(c: tazuna.CommandContext(Records, Caller, Int)) {
      Ok([Noted(c.input)])
    },
    ensures: [],
  )
}

/// The answer to `send` adds again, so each answer starts the reaction's sends anew.
fn notify() -> tazuna.Reaction(Records, Event) {
  tazuna.reaction(
    name: "notify",
    react: fn(_c: tazuna.ReactionContext(Records), e: Event) {
      case e {
        Added(got) -> [
          tazuna.request_command(command: send(), input: got, on_answer: fn(_a) {
            [Added(got)]
          }),
          tazuna.send_command(command: note(), input: got, on_answer: fn(_a) {
            []
          }),
          tazuna.send_command(
            command: note(),
            input: got + 1,
            on_answer: fn(_a) { [] },
          ),
        ]
        Noted(_) -> []
      }
    },
  )
}

fn counter() -> tazuna.Service(Records) {
  tazuna.service(
    name: "counter",
    initial: Records(total: 0),
    apply: apply,
    declarations: [
      tazuna.declare_command(add()),
      tazuna.declare_command(note()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [notify()],
    invariants: [tazuna.rule("not negative", fn(r: Records) { r.total >= 0 })],
    deadlines: [],
    cascade: 4,
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [
    tazuna.external(owner: Mail, name: "mail", declarations: [
      tazuna.declare_external_command(send()),
    ]),
  ])
}

pub fn model() -> tazuna.Model {
  tazuna.model(
    resource_limit: 50_000_000,
    tries: 100_000,
    budgets: tazuna.budgets(
      questions: tazuna.no_limit(),
      states: tazuna.no_limit(),
      transitions: tazuna.no_limit(),
    ),
    scopes: [
      tazuna.scope(
        service: counter(),
        bounds: tazuna.bounds(at_most: 1, except: []),
        explore: tazuna.explore(
          depth: 1,
          states: 50,
          items_at_most: 1,
          waits: [],
          values: [],
        ),
        search: tazuna.search(steps: 2),
      ),
    ],
  )
}

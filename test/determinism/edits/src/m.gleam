import gleam/option.{type Option}
import tazuna.{type CommandContext}

pub type Records {
  Records(total: Int, last: Option(Int))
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

pub type Bounced {
  Bounced
}

fn send() -> tazuna.ExternalCommand(Mail, Int, Nil, Bounced) {
  tazuna.external_command(name: "send")
}

fn apply(ctx: tazuna.ApplyContext(Records), e: Event) -> Records {
  let r = ctx.records
  case e {
    Added(amount:) -> Records(..r, total: r.total + amount)
    Audited(got) -> Records(..r, last: option.Some(got))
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
    decide: fn(c: CommandContext(Records, Caller, Int)) { Ok([Added(c.input)]) },
    ensures: [
      tazuna.rule("grows", fn(after: tazuna.After(Records, Caller, Int)) {
        after.records.total > after.ctx.records.total
      }),
    ],
  )
}

fn audit() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Int,
  tazuna.Never,
  tazuna.Sendable,
) {
  tazuna.command(
    name: "audit",
    callers: tazuna.own(),
    accepts: [],
    decide: fn(c: CommandContext(Records, Caller, Int)) {
      Ok([Audited(c.input)])
    },
    ensures: [],
  )
}

/// A generic helper written once and used at two types: each use is its own place.
fn audit_noting(got: Int, _note: a) -> tazuna.Effect(Event) {
  tazuna.send_command(command: audit(), input: got, on_answer: fn(_a) { [] })
}

fn notify() -> tazuna.Reaction(Records, Event) {
  tazuna.reaction(
    name: "notify",
    react: fn(_c: tazuna.ReactionContext(Records), e: Event) {
      case e {
        Added(got) -> [
          tazuna.request_command(command: send(), input: got, on_answer: fn(_a) {
            [Audited(got)]
          }),
          tazuna.send_command(command: audit(), input: got, on_answer: fn(_a) {
            []
          }),
          audit_noting(got, Nil),
        ]
        Audited(_) -> []
      }
    },
  )
}

fn recheck() -> tazuna.Reaction(Records, Event) {
  tazuna.reaction(
    name: "recheck",
    react: fn(_c: tazuna.ReactionContext(Records), e: Event) {
      case e {
        Added(got) -> [
          tazuna.send_command(command: audit(), input: got, on_answer: fn(_a) {
            [Audited(got)]
          }),
          tazuna.send_command(
            command: audit(),
            input: got + 1,
            on_answer: fn(_a) { [] },
          ),
          audit_noting(got, 0),
        ]
        Audited(got) -> [
          tazuna.request_command(command: send(), input: got, on_answer: fn(_a) {
            []
          }),
        ]
      }
    },
  )
}

fn counter() -> tazuna.Service(Records) {
  tazuna.service(
    name: "counter",
    initial: Records(total: 0, last: option.None),
    apply: apply,
    declarations: [
      tazuna.declare_command(add()),
      tazuna.declare_command(audit()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [notify(), recheck()],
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
          depth: 2,
          states: 50,
          items_at_most: 1,
          waits: [],
          values: [],
        ),
        search: tazuna.search(steps: 3),
      ),
    ],
  )
}

pub type Mail {
  Mail
}

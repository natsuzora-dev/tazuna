import gleam/option
import tazuna
import tazuna/duration
import tazuna/instant

pub type Records {
  Records(total: Int)
}

pub type Event {
  Added(amount: Int)
}

pub type Caller {
  User
}

pub type Marks {
  Marks(
    h: option.Option(instant.Instant),
    at: option.Option(instant.Instant),
    hit: Bool,
  )
}

pub type MarkEvent {
  Opened(h: instant.Instant)
  Marked(at: instant.Instant)
  Hit
}

pub type Miss {
  Miss
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [tazuna.any_service(counter()), tazuna.any_service(probe())],
    externals: [
      tazuna.external(owner: Mail, name: "mail", declarations: [
        tazuna.declare_external_command(send()),
      ]),
    ],
  )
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
          depth: 0,
          states: 1,
          items_at_most: 1,
          waits: [],
          values: [],
        ),
        search: tazuna.search(steps: 5),
      ),
      tazuna.scope(
        service: probe(),
        bounds: tazuna.bounds(at_most: 1, except: []),
        explore: tazuna.explore(
          depth: 5,
          states: 10_000,
          items_at_most: 1,
          waits: [],
          values: [
            tazuna.values(
              of: tazuna.command_input(open()),
              ints: [1],
              strings: [],
              dates: [],
              outside_ids: 0,
            ),
            tazuna.values(
              of: tazuna.command_input(mark()),
              ints: [1],
              strings: [],
              dates: [],
              outside_ids: 0,
            ),
            tazuna.values(
              of: tazuna.command_input(check()),
              ints: [1],
              strings: [],
              dates: [],
              outside_ids: 0,
            ),
          ],
        ),
        search: tazuna.search(steps: 5),
      ),
    ],
  )
}

fn counter() -> tazuna.Service(Records) {
  tazuna.service(
    name: "counter",
    initial: Records(total: 0),
    apply: apply,
    declarations: [
      tazuna.declare_command(add()),
      tazuna.declare_command(audit()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [notify()],
    invariants: [
      tazuna.rule("not negative", fn(records: Records) { records.total >= 0 }),
    ],
    deadlines: [],
    cascade: 1,
  )
}

fn apply(ctx: tazuna.ApplyContext(Records), event: Event) -> Records {
  let records = ctx.records
  case event {
    Added(n) -> Records(total: records.total + n)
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
    accepts: [tazuna.rule("positive", fn(n: Int) { n > 0 })],
    decide: fn(ctx: tazuna.CommandContext(Records, Caller, Int)) {
      Ok([Added(ctx.input)])
    },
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
    decide: fn(_ctx: tazuna.CommandContext(Records, Caller, Int)) { Ok([]) },
    ensures: [
      tazuna.rule("grows", fn(after: tazuna.After(Records, Caller, Int)) {
        after.records.total > after.ctx.records.total
      }),
    ],
  )
}

fn notify() -> tazuna.Reaction(Records, Event) {
  tazuna.reaction(
    name: "notify",
    react: fn(_ctx: tazuna.ReactionContext(Records), event: Event) {
      case event {
        Added(n) -> [
          tazuna.request_command(
            command: send(),
            input: n,
            on_answer: fn(_answer) { [] },
          ),
          tazuna.send_command(
            command: audit(),
            input: n,
            on_answer: fn(_answer) { [] },
          ),
        ]
      }
    },
  )
}

fn probe() -> tazuna.Service(Marks) {
  tazuna.service(
    name: "probe",
    initial: Marks(h: option.None, at: option.None, hit: False),
    apply: apply_mark,
    declarations: [
      tazuna.declare_command(open()),
      tazuna.declare_command(mark()),
      tazuna.declare_command(check()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade: 1,
  )
}

fn apply_mark(ctx: tazuna.ApplyContext(Marks), event: MarkEvent) -> Marks {
  let records = ctx.records
  case event {
    Opened(h) -> Marks(..records, h: option.Some(h))
    Marked(at) -> Marks(..records, at: option.Some(at))
    Hit -> Marks(..records, hit: True)
  }
}

fn open() -> tazuna.Command(
  Marks,
  MarkEvent,
  Caller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "open",
    callers: tazuna.outside(User, []),
    accepts: [],
    decide: fn(ctx: tazuna.CommandContext(Marks, Caller, Int)) {
      Ok([Opened(instant.add(ctx.now, duration.milliseconds(1000)))])
    },
    ensures: [],
  )
}

fn mark() -> tazuna.Command(
  Marks,
  MarkEvent,
  Caller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "mark",
    callers: tazuna.outside(User, []),
    accepts: [],
    decide: fn(ctx: tazuna.CommandContext(Marks, Caller, Int)) {
      Ok([Marked(instant.add(ctx.now, duration.milliseconds(50)))])
    },
    ensures: [],
  )
}

fn check() -> tazuna.Command(
  Marks,
  MarkEvent,
  Caller,
  Int,
  Miss,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "check",
    callers: tazuna.outside(User, []),
    accepts: [],
    decide: fn(ctx: tazuna.CommandContext(Marks, Caller, Int)) {
      case ctx.records.h, ctx.records.at {
        option.Some(h), option.Some(at) ->
          case
            instant.is_after(
              instant.add(ctx.now, duration.milliseconds(30)),
              at,
            )
            && instant.is_after(
              at,
              instant.add(ctx.now, duration.milliseconds(10)),
            )
            && instant.is_before(
              instant.add(ctx.now, duration.milliseconds(200)),
              h,
            )
            && instant.is_after(
              instant.add(ctx.now, duration.milliseconds(210)),
              h,
            )
          {
            True -> Ok([Hit])
            False -> Error(Miss)
          }
        _, _ -> Error(Miss)
      }
    },
    ensures: [],
  )
}

fn send() -> tazuna.ExternalCommand(Mail, Int, Nil, tazuna.Never) {
  tazuna.external_command(name: "send")
}

pub type Mail {
  Mail
}

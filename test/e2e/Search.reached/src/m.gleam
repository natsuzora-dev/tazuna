import gleam/option.{type Option, None, Some}
import tazuna.{type CommandContext}
import tazuna/duration
import tazuna/instant.{type Instant}

pub type Records {
  Records(total: Int)
}

pub type Event {
  Added(amount: Int)
}

pub type Caller {
  User
}

fn send() -> tazuna.ExternalCommand(Int, Nil, Nil) {
  tazuna.external_command(name: "send")
}

fn apply(ctx: tazuna.ApplyContext(Records), e: Event) -> Records {
  let r = ctx.records
  case e {
    Added(n) -> Records(total: r.total + n)
  }
}

fn add() -> tazuna.Command(Records, Event, Caller, Int, tazuna.Never) {
  tazuna.command(
    name: "add",
    callers: [tazuna.Outside(User)],
    accepts: fn(n: Int) { [#("positive", n > 0)] },
    decide: fn(c: CommandContext(Records, Int, Caller)) { Ok([Added(c.input)]) },
    ensures: fn(c: CommandContext(Records, Int, Caller), r: Records) {
      [#("grows", r.total > c.records.total)]
    },
  )
}

fn audit() -> tazuna.Command(Records, Event, Caller, Int, tazuna.Never) {
  tazuna.command(
    name: "audit",
    callers: [tazuna.Own],
    accepts: fn(_n: Int) { [] },
    decide: fn(_c: CommandContext(Records, Int, Caller)) { Ok([]) },
    ensures: fn(_c, _r) { [] },
  )
}

fn notify() -> tazuna.Reaction(Records, Event) {
  tazuna.reaction(
    name: "notify",
    react: fn(_c: tazuna.ReactionContext(Records), e: Event) {
      case e {
        Added(n) -> [
          tazuna.request_command(command: send(), input: n, on_answer: fn(_a) {
            []
          }),
          tazuna.send_command(command: audit(), input: n, on_answer: fn(_a) {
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
    init: Records(total: 0),
    apply: apply,
    subscribes: [],
    declares: [tazuna.declare_command(add()), tazuna.declare_command(audit())],
    machines: [],
    reactions: [notify()],
    invariants: fn(r: Records) { [#("not negative", r.total >= 0)] },
    responses: [],
    cascade: 1,
    scenarios: [],
  )
}

pub type Marks {
  Marks(h: Option(Instant), at: Option(Instant), hit: Bool)
}

pub type MarkEvent {
  Opened(h: Instant)
  Marked(at: Instant)
  Hit
}

pub type Miss {
  Miss
}

fn apply_mark(ctx: tazuna.ApplyContext(Marks), e: MarkEvent) -> Marks {
  let r = ctx.records
  case e {
    Opened(h) -> Marks(..r, h: Some(h))
    Marked(at) -> Marks(..r, at: Some(at))
    Hit -> Marks(..r, hit: True)
  }
}

fn open() -> tazuna.Command(Marks, MarkEvent, Caller, Int, tazuna.Never) {
  tazuna.command(
    name: "open",
    callers: [tazuna.Outside(User)],
    accepts: fn(_n: Int) { [] },
    decide: fn(c: CommandContext(Marks, Int, Caller)) {
      Ok([Opened(instant.add(c.now, duration.milliseconds(1000)))])
    },
    ensures: fn(_c, _r) { [] },
  )
}

fn mark() -> tazuna.Command(Marks, MarkEvent, Caller, Int, tazuna.Never) {
  tazuna.command(
    name: "mark",
    callers: [tazuna.Outside(User)],
    accepts: fn(_n: Int) { [] },
    decide: fn(c: CommandContext(Marks, Int, Caller)) {
      Ok([Marked(instant.add(c.now, duration.milliseconds(50)))])
    },
    ensures: fn(_c, _r) { [] },
  )
}

fn check() -> tazuna.Command(Marks, MarkEvent, Caller, Int, Miss) {
  tazuna.command(
    name: "check",
    callers: [tazuna.Outside(User)],
    accepts: fn(_n: Int) { [] },
    decide: fn(c: CommandContext(Marks, Int, Caller)) {
      case c.records.h, c.records.at {
        Some(h), Some(at) ->
          case
            instant.is_after(instant.add(c.now, duration.milliseconds(30)), at)
            && instant.is_after(
              at,
              instant.add(c.now, duration.milliseconds(10)),
            )
            && instant.is_before(
              instant.add(c.now, duration.milliseconds(200)),
              h,
            )
            && instant.is_after(
              instant.add(c.now, duration.milliseconds(210)),
              h,
            )
          {
            True -> Ok([Hit])
            False -> Error(Miss)
          }
        _, _ -> Error(Miss)
      }
    },
    ensures: fn(_c, _r) { [] },
  )
}

fn probe() -> tazuna.Service(Marks) {
  tazuna.service(
    name: "probe",
    init: Marks(h: None, at: None, hit: False),
    apply: apply_mark,
    subscribes: [],
    declares: [
      tazuna.declare_command(open()),
      tazuna.declare_command(mark()),
      tazuna.declare_command(check()),
    ],
    machines: [],
    reactions: [],
    invariants: fn(_r: Marks) { [] },
    responses: [],
    cascade: 1,
    scenarios: [],
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [tazuna.erase_service(counter()), tazuna.erase_service(probe())],
    externals: [
      tazuna.external(name: "mail", declares: [
        tazuna.declare_external_command(send()),
      ]),
    ],
  )
}

pub fn model() -> tazuna.Model {
  tazuna.model(resource_limit: 50_000_000, budgets: [], scopes: [
    tazuna.scope(
      service: counter(),
      creates: [],
      others_at_most: 1,
      steps: 5,
      explore_depth: 0,
      explore_states: 1,
      waits: [],
      values: [],
    ),
    tazuna.scope(
      service: probe(),
      creates: [],
      others_at_most: 1,
      steps: 5,
      explore_depth: 5,
      explore_states: 10_000,
      waits: [],
      values: [
        tazuna.values(of: tazuna.declare_command(open()), try: [
          tazuna.ints([1]),
        ]),
        tazuna.values(of: tazuna.declare_command(mark()), try: [
          tazuna.ints([1]),
        ]),
        tazuna.values(of: tazuna.declare_command(check()), try: [
          tazuna.ints([1]),
        ]),
      ],
    ),
  ])
}

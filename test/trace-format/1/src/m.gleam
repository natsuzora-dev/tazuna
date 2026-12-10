import gleam/option.{type Option, None, Some}
import tazuna.{type CommandContext, type Id, type QueryContext}
import tazuna/bag.{type Bag}
import tazuna/date.{type Date}
import tazuna/duration
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

pub type Records {
  Records(total: Int, first: Option(Id), moved_at: Option(Instant))
}

/// Every kind of value a trace writes: a custom type, an option, a date, a bag, a table, an integer past 2^53, a
/// string beyond ASCII, a tuple and a list.
pub type Note {
  Note(
    day: Date,
    amounts: Bag(Int),
    names: Table(String, Bool),
    big: Int,
    text: String,
    maybe: Option(Int),
    pair: #(Int, String),
    items: List(Int),
  )
}

pub type Event {
  Added(amount: Int)
  Noted(note: Note)
  Ticked(at: Int)
  Tagged(id: Id)
  Made(id: Id)
  Pinged
}

pub type Caller {
  User
}

pub type Rejection {
  TooBig
}

pub type Phase {
  Idle
  Waiting
  Pinging
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [
    tazuna.external(owner: Mail, name: "mail", declarations: [
      tazuna.declare_external_command(send()),
    ]),
    tazuna.external(owner: Clock, name: "clock", declarations: [
      tazuna.declare_source(tick()),
    ]),
  ])
}

fn counter() -> tazuna.Service(Records) {
  tazuna.service(
    name: "counter",
    initial: Records(total: 0, first: None, moved_at: None),
    apply: apply,
    declarations: [
      tazuna.declare_command(add()),
      tazuna.declare_query(total()),
      tazuna.declare_command(pair()),
      tazuna.declare_query(is_first()),
      tazuna.declare_command(note()),
    ],
    subscriptions: [
      tazuna.subscribe(to: tick(), wrap: fn(at: Int) { Ticked(at) }),
    ],
    machines: [tazuna.any_machine(watch())],
    reactions: [],
    invariants: invariants(),
    responses: [],
    cascade: 3,
    scenarios: [basic()],
  )
}

fn apply(ctx: tazuna.ApplyContext(Records), event: Event) -> Records {
  let records = ctx.records
  case event, records.first {
    Added(n), _ ->
      Records(
        ..records,
        total: records.total + n,
        moved_at: case records.total {
          0 -> Some(ctx.now)
          _ -> records.moved_at
        },
      )
    Made(id), None -> Records(..records, first: Some(id))
    Made(_), Some(_) | Tagged(_), _ | Pinged, _ | Noted(_), _ | Ticked(_), _ ->
      records
  }
}

fn add() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Int,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "add",
    callers: tazuna.outside(User, []),
    accepts: [tazuna.rule("positive", fn(n: Int) { n > 0 })],
    decide: fn(ctx: CommandContext(Records, Caller, Int)) {
      use <- tazuna.require(ctx.input < 100, or: TooBig)
      Ok([Added(ctx.input), Tagged(tazuna.fresh(ctx.fresh, "tag"))])
    },
    ensures: [
      tazuna.rule("grows", fn(after: tazuna.After(Records, Caller, Int)) {
        after.records.total > after.ctx.records.total
      }),
    ],
  )
}

fn tick() -> tazuna.Source(Clock, Int) {
  tazuna.source(name: "tick")
}

fn note() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Note,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "note",
    callers: tazuna.outside(User, []),
    accepts: [],
    decide: fn(ctx: CommandContext(Records, Caller, Note)) {
      Ok([Noted(ctx.input)])
    },
    ensures: [],
  )
}

fn total() -> tazuna.Query(Records, Caller, Nil, Int, tazuna.OutsideOnly) {
  tazuna.query(
    name: "total",
    callers: tazuna.outside(User, []),
    accepts: [],
    resolve: fn(ctx: QueryContext(Records, Caller, Nil)) { ctx.records.total },
  )
}

fn pair() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Nil,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "pair",
    callers: tazuna.outside(User, []),
    accepts: [],
    decide: fn(ctx: CommandContext(Records, Caller, Nil)) {
      Ok([
        Made(tazuna.fresh(ctx.fresh, "first")),
        Made(tazuna.fresh(ctx.fresh, "second")),
      ])
    },
    ensures: [],
  )
}

fn is_first() -> tazuna.Query(Records, Caller, Id, Bool, tazuna.OutsideOnly) {
  tazuna.query(
    name: "is_first",
    callers: tazuna.outside(User, []),
    accepts: [],
    resolve: fn(ctx: QueryContext(Records, Caller, Id)) {
      ctx.records.first == Some(ctx.input)
    },
  )
}

fn watch() -> tazuna.Machine(Records, Event, Int, Phase) {
  tazuna.machine(
    name: "watch",
    instances: fn(records: Records) {
      case records.total > 0 {
        True -> bag.from_list([0])
        False -> bag.from_list([])
      }
    },
    initial: Idle,
    on: fn(ctx: tazuna.MachineContext(Records, Int, Phase), event: Event) {
      case ctx.state, event {
        Idle, Added(_) -> tazuna.Enter(Waiting)
        _, _ -> tazuna.Stay
      }
    },
    timers: tazuna.timers(
      due: fn(ctx: tazuna.TimerContext(Records, Int, Phase)) {
        case ctx.state, ctx.records.moved_at {
          Waiting, Some(moved_at) ->
            Some(tazuna.Timer(
              at: instant.add(moved_at, duration.milliseconds(10)),
              enter: Pinging,
            ))
          _, _ -> None
        }
      },
      firing: tazuna.late_by_at_most(duration.milliseconds(0)),
    ),
    effect: fn(ctx: tazuna.MachineContext(Records, Int, Phase)) {
      case ctx.state {
        Pinging -> [
          tazuna.request_command(
            command: send(),
            input: ctx.records.total,
            on_answer: fn(answer) {
              case answer {
                Ok(Nil) -> [Pinged]
                Error(_) -> []
              }
            },
          ),
        ]
        _ -> []
      }
    },
    invariants: [],
  )
}

fn invariants() -> List(tazuna.Rule(Records)) {
  [tazuna.rule("under 50", fn(records: Records) { records.total < 50 })]
}

fn basic() -> tazuna.Scenario(Records, Event, Caller) {
  tazuna.scenario(
    name: "basic",
    first: tazuna.step_command(command: add(), caller: User, input: 5),
    others: [
      tazuna.step_query(query: total(), caller: User, input: Nil),
      tazuna.step_command(command: add(), caller: User, input: 0),
      tazuna.step_command(command: add(), caller: User, input: 100),
      tazuna.step_command(command: pair(), caller: User, input: Nil),
      tazuna.step_command(
        command: note(),
        caller: User,
        input: Note(
          day: date.from_epoch_day(-1),
          amounts: bag.from_list([2, 1, 2]),
          names: table.from_list([#("b", True), #("a", False)]),
          big: 123_456_789_012_345_678_901,
          text: "für \"q\"",
          maybe: Some(-3),
          pair: #(7, "x"),
          items: [3, 1],
        ),
      ),
      tazuna.step_event(source: tick(), value: 42),
      tazuna.step_command(command: add(), caller: User, input: 1),
      tazuna.step_wait(for: duration.milliseconds(10)),
      tazuna.step_timer(machine: watch(), key: 0),
      tazuna.step_answer_command(
        command: send(),
        requester: tazuna.from_machine(machine: watch(), key: 0),
        with: Ok(Nil),
      ),
    ],
  )
}

fn send() -> tazuna.ExternalCommand(Mail, Int, Nil, Nil) {
  tazuna.external_command(name: "send")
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
          values: [
            tazuna.values(
              of: tazuna.command_input(note()),
              ints: [1],
              strings: ["a"],
              dates: [date.from_epoch_day(1)],
              outside_ids: 0,
            ),
            tazuna.values(
              of: tazuna.query_input(is_first()),
              ints: [],
              strings: [],
              dates: [],
              outside_ids: 1,
            ),
            tazuna.values(
              of: tazuna.source_input(tick()),
              ints: [1],
              strings: [],
              dates: [],
              outside_ids: 0,
            ),
          ],
        ),
        search: tazuna.search(steps: 1),
      ),
    ],
  )
}

pub type Mail {
  Mail
}

pub type Clock {
  Clock
}

import gleam/option
import tazuna
import tazuna/bag
import tazuna/date
import tazuna/duration
import tazuna/instant
import tazuna/table

pub type Records {
  Records(
    total: Int,
    first: option.Option(tazuna.Id),
    moved_at: option.Option(instant.Instant),
  )
}

/// Every kind of value a trace writes: a custom type, an option, a date, a bag, a table, an integer past 2^53, a
/// string beyond ASCII, a tuple and a list.
pub type Note {
  Note(
    day: date.Date,
    amounts: bag.Bag(Int),
    names: table.Table(String, Bool),
    big: Int,
    text: String,
    maybe: option.Option(Int),
    pair: #(Int, String),
    items: List(Int),
  )
}

pub type Event {
  Added(amount: Int)
  Noted(note: Note)
  Ticked(at: Int)
  Tagged(id: tazuna.Id)
  Made(id: tazuna.Id)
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
    initial: Records(total: 0, first: option.None, moved_at: option.None),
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
    deadlines: [],
    cascade: 3,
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
          0 -> option.Some(ctx.now)
          _ -> records.moved_at
        },
      )
    Made(id), option.None -> Records(..records, first: option.Some(id))
    Made(_), option.Some(_)
    | Tagged(_), _
    | Pinged, _
    | Noted(_), _
    | Ticked(_), _
    -> records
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
    decide: fn(ctx: tazuna.CommandContext(Records, Caller, Int)) {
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
    decide: fn(ctx: tazuna.CommandContext(Records, Caller, Note)) {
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
    resolve: fn(ctx: tazuna.QueryContext(Records, Caller, Nil)) {
      ctx.records.total
    },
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
    decide: fn(ctx: tazuna.CommandContext(Records, Caller, Nil)) {
      Ok([
        Made(tazuna.fresh(ctx.fresh, "first")),
        Made(tazuna.fresh(ctx.fresh, "second")),
      ])
    },
    ensures: [],
  )
}

fn is_first() -> tazuna.Query(
  Records,
  Caller,
  tazuna.Id,
  Bool,
  tazuna.OutsideOnly,
) {
  tazuna.query(
    name: "is_first",
    callers: tazuna.outside(User, []),
    accepts: [],
    resolve: fn(ctx: tazuna.QueryContext(Records, Caller, tazuna.Id)) {
      ctx.records.first == option.Some(ctx.input)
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
          Waiting, option.Some(moved_at) ->
            option.Some(tazuna.Timer(
              at: instant.add(moved_at, duration.milliseconds(10)),
              enter: Pinging,
            ))
          _, _ -> option.None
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

fn send() -> tazuna.ExternalCommand(Mail, Int, Nil, tazuna.Never) {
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

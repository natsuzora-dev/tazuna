import gleam/option
import tazuna
import tazuna/bag
import tazuna/date
import tazuna/duration
import tazuna/instant
import tazuna/table

pub type Data {
  Data(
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
    tazuna.external(name: "mail", declarations: [
      tazuna.declare_external_command(send()),
    ]),
    tazuna.external(name: "clock", declarations: [
      tazuna.declare_topic(tick()),
    ]),
  ])
}

fn counter() -> tazuna.Service(Data) {
  tazuna.service(
    name: "counter",
    initial: Data(total: 0, first: option.None, moved_at: option.None),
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
    cascade_limit: 3,
  )
}

fn apply(ctx: tazuna.ApplyContext(Data), event: Event) -> Data {
  let data = ctx.data
  case event, data.first {
    Added(n), _ ->
      Data(..data, total: data.total + n, moved_at: case data.total {
        0 -> option.Some(ctx.now)
        _ -> data.moved_at
      })
    Made(id), option.None -> Data(..data, first: option.Some(id))
    Made(_), option.Some(_)
    | Tagged(_), _
    | Pinged, _
    | Noted(_), _
    | Ticked(_), _
    -> data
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
      use <- tazuna.require(ctx.payload < 100, or: TooBig)
      Ok([Added(ctx.payload), Tagged(tazuna.fresh(ctx.fresh, "tag"))])
    },
    ensures: [
      tazuna.rule("grows", fn(after: tazuna.After(Data, Caller, Int)) {
        after.data.total > after.ctx.data.total
      }),
    ],
  )
}

fn tick() -> tazuna.Topic(Int) {
  tazuna.topic()
}

fn note() -> tazuna.Command(
  Data,
  Event,
  Caller,
  Note,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, Note)) {
      Ok([Noted(ctx.payload)])
    },
    ensures: [],
  )
}

fn total() -> tazuna.Query(Data, Caller, Nil, Int, tazuna.OutsideOnly) {
  tazuna.query(
    callers: tazuna.outside(User, []),
    validates: [],
    resolve: fn(ctx: tazuna.QueryContext(Data, Caller, Nil)) { ctx.data.total },
  )
}

fn pair() -> tazuna.Command(
  Data,
  Event,
  Caller,
  Nil,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, Nil)) {
      Ok([
        Made(tazuna.fresh(ctx.fresh, "first")),
        Made(tazuna.fresh(ctx.fresh, "second")),
      ])
    },
    ensures: [],
  )
}

fn is_first() -> tazuna.Query(Data, Caller, tazuna.Id, Bool, tazuna.OutsideOnly) {
  tazuna.query(
    callers: tazuna.outside(User, []),
    validates: [],
    resolve: fn(ctx: tazuna.QueryContext(Data, Caller, tazuna.Id)) {
      ctx.data.first == option.Some(ctx.payload)
    },
  )
}

fn watch() -> tazuna.Machine(Data, Event, Int, Phase) {
  tazuna.machine(
    name: "watch",
    instances: fn(data: Data) {
      case data.total > 0 {
        True -> bag.from_list([0])
        False -> bag.from_list([])
      }
    },
    initial: Idle,
    on: fn(ctx: tazuna.MachineContext(Data, Int, Phase), event: Event) {
      case ctx.state, event {
        Idle, Added(_) -> tazuna.Enter(Waiting)
        _, _ -> tazuna.Stay
      }
    },
    timers: tazuna.timers(
      due: fn(ctx: tazuna.TimerContext(Data, Int, Phase)) {
        case ctx.state, ctx.data.moved_at {
          Waiting, option.Some(moved_at) ->
            option.Some(tazuna.Timer(
              at: instant.add(moved_at, duration.milliseconds(10)),
              enter: Pinging,
            ))
          _, _ -> option.None
        }
      },
      lateness: tazuna.late_by_at_most(duration.milliseconds(0)),
    ),
    entry: fn(ctx: tazuna.MachineContext(Data, Int, Phase)) {
      case ctx.state {
        Pinging -> [
          tazuna.request_external_command(
            command: send(),
            payload: ctx.data.total,
            on_response: fn(response) {
              case response {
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

fn invariants() -> List(tazuna.Rule(Data)) {
  [tazuna.rule("under_50", fn(data: Data) { data.total < 50 })]
}

fn send() -> tazuna.ExternalCommand(Int, Nil, tazuna.Never) {
  tazuna.external_command()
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
            strings: ["a"],
            dates: [date.from_epoch_day(1)],
            outside_ids: 0,
          ),
          except: [
            tazuna.values_for(
              of: tazuna.query_input(is_first()),
              values: tazuna.values(
                ints: [],
                strings: [],
                dates: [],
                outside_ids: 1,
              ),
            ),
            tazuna.values_for(
              of: tazuna.topic_input(tick()),
              values: tazuna.values(
                ints: [1],
                strings: [],
                dates: [],
                outside_ids: 0,
              ),
            ),
          ],
        ),
        search: tazuna.search(max_steps: 1),
      ),
    ],
  )
}

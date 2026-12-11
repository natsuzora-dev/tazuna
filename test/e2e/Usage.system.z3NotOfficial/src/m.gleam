import gleam/option
import tazuna
import tazuna/bag
import tazuna/duration
import tazuna/instant

pub type Data {
  Data(
    total: Int,
    first: option.Option(tazuna.Id),
    moved_at: option.Option(instant.Instant),
  )
}

pub type Event {
  Added(amount: Int)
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

fn send() -> tazuna.ExternalCommand(Int, Nil, tazuna.Never) {
  tazuna.external_command()
}

fn apply(ctx: tazuna.ApplyContext(Data), e: Event) -> Data {
  let r = ctx.data
  case e, r.first {
    Added(n), _ ->
      Data(..r, total: r.total + n, moved_at: case r.total {
        0 -> option.Some(ctx.now)
        _ -> r.moved_at
      })
    Made(id), option.None -> Data(..r, first: option.Some(id))
    Made(_), option.Some(_) | Tagged(_), _ | Pinged, _ -> r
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
    decide: fn(c: tazuna.CommandContext(Data, Caller, Int)) {
      use <- tazuna.require(c.payload < 100, or: TooBig)
      Ok([Added(c.payload), Tagged(tazuna.fresh(c.fresh, "tag"))])
    },
    ensures: [
      tazuna.rule("grows", fn(after: tazuna.After(Data, Caller, Int)) {
        after.data.total > after.ctx.data.total
      }),
    ],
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
    decide: fn(c: tazuna.CommandContext(Data, Caller, Nil)) {
      Ok([
        Made(tazuna.fresh(c.fresh, "first")),
        Made(tazuna.fresh(c.fresh, "second")),
      ])
    },
    ensures: [],
  )
}

fn is_first() -> tazuna.Query(Data, Caller, tazuna.Id, Bool, tazuna.OutsideOnly) {
  tazuna.query(
    callers: tazuna.outside(User, []),
    validates: [],
    resolve: fn(c: tazuna.QueryContext(Data, Caller, tazuna.Id)) {
      c.data.first == option.Some(c.payload)
    },
  )
}

fn total() -> tazuna.Query(Data, Caller, Nil, Int, tazuna.OutsideOnly) {
  tazuna.query(
    callers: tazuna.outside(User, []),
    validates: [],
    resolve: fn(c: tazuna.QueryContext(Data, Caller, Nil)) { c.data.total },
  )
}

fn watch() -> tazuna.Machine(Data, Event, Int, Phase) {
  tazuna.machine(
    name: "watch",
    instances: fn(r: Data) {
      case r.total > 0 {
        True -> bag.from_list([0])
        False -> bag.from_list([])
      }
    },
    initial: Idle,
    on: fn(c: tazuna.MachineContext(Data, Int, Phase), e: Event) {
      case c.state, e {
        Idle, Added(_) -> tazuna.Enter(Waiting)
        _, _ -> tazuna.Stay
      }
    },
    timers: tazuna.timers(
      due: fn(c: tazuna.TimerContext(Data, Int, Phase)) {
        case c.state, c.data.moved_at {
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
    entry: fn(c: tazuna.MachineContext(Data, Int, Phase)) {
      case c.state {
        Pinging -> [
          tazuna.request_external_command(
            command: send(),
            payload: c.data.total,
            on_response: fn(a) {
              case a {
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
    ],
    subscriptions: [],
    machines: [tazuna.any_machine(watch())],
    reactions: [],
    invariants: [tazuna.rule("under 50", fn(r: Data) { r.total < 50 })],
    deadlines: [],
    cascade_limit: 3,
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
      questions: tazuna.no_limit(),
      states: tazuna.no_limit(),
      transitions: tazuna.no_limit(),
    ),
    scopes: [
      tazuna.scope(
        service: counter(),
        bounds: tazuna.bounds(max_items: 1, except: []),
        explore: tazuna.explore(
          max_depth: 0,
          max_states: 1,
          items_at_most: 1,
          advances: [],
          values: [
            tazuna.values(
              of: tazuna.query_input(is_first()),
              ints: [],
              strings: [],
              dates: [],
              outside_ids: 1,
            ),
          ],
        ),
        search: tazuna.search(max_steps: 1),
      ),
    ],
  )
}

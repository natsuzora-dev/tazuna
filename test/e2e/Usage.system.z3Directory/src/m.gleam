import gleam/option
import tazuna
import tazuna/bag
import tazuna/duration
import tazuna/instant

pub type Records {
  Records(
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

fn send() -> tazuna.ExternalCommand(Mail, Int, Nil, tazuna.Never) {
  tazuna.external_command(name: "send")
}

fn apply(ctx: tazuna.ApplyContext(Records), e: Event) -> Records {
  let r = ctx.records
  case e, r.first {
    Added(n), _ ->
      Records(..r, total: r.total + n, moved_at: case r.total {
        0 -> option.Some(ctx.now)
        _ -> r.moved_at
      })
    Made(id), option.None -> Records(..r, first: option.Some(id))
    Made(_), option.Some(_) | Tagged(_), _ | Pinged, _ -> r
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
    decide: fn(c: tazuna.CommandContext(Records, Caller, Int)) {
      use <- tazuna.require(c.input < 100, or: TooBig)
      Ok([Added(c.input), Tagged(tazuna.fresh(c.fresh, "tag"))])
    },
    ensures: [
      tazuna.rule("grows", fn(after: tazuna.After(Records, Caller, Int)) {
        after.records.total > after.ctx.records.total
      }),
    ],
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
    decide: fn(c: tazuna.CommandContext(Records, Caller, Nil)) {
      Ok([
        Made(tazuna.fresh(c.fresh, "first")),
        Made(tazuna.fresh(c.fresh, "second")),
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
    resolve: fn(c: tazuna.QueryContext(Records, Caller, tazuna.Id)) {
      c.records.first == option.Some(c.input)
    },
  )
}

fn total() -> tazuna.Query(Records, Caller, Nil, Int, tazuna.OutsideOnly) {
  tazuna.query(
    name: "total",
    callers: tazuna.outside(User, []),
    accepts: [],
    resolve: fn(c: tazuna.QueryContext(Records, Caller, Nil)) {
      c.records.total
    },
  )
}

fn watch() -> tazuna.Machine(Records, Event, Int, Phase) {
  tazuna.machine(
    name: "watch",
    instances: fn(r: Records) {
      case r.total > 0 {
        True -> bag.from_list([0])
        False -> bag.from_list([])
      }
    },
    initial: Idle,
    on: fn(c: tazuna.MachineContext(Records, Int, Phase), e: Event) {
      case c.state, e {
        Idle, Added(_) -> tazuna.Enter(Waiting)
        _, _ -> tazuna.Stay
      }
    },
    timers: tazuna.timers(
      due: fn(c: tazuna.TimerContext(Records, Int, Phase)) {
        case c.state, c.records.moved_at {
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
    effect: fn(c: tazuna.MachineContext(Records, Int, Phase)) {
      case c.state {
        Pinging -> [
          tazuna.request_command(
            command: send(),
            input: c.records.total,
            on_answer: fn(a) {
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
    ],
    subscriptions: [],
    machines: [tazuna.any_machine(watch())],
    reactions: [],
    invariants: [tazuna.rule("under 50", fn(r: Records) { r.total < 50 })],
    deadlines: [],
    cascade: 3,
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
          depth: 0,
          states: 1,
          items_at_most: 1,
          waits: [],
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
        search: tazuna.search(steps: 1),
      ),
    ],
  )
}

pub type Mail {
  Mail
}

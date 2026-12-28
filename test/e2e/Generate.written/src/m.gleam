import gleam/option
import tazuna
import tazuna/bag
import tazuna/duration
import tazuna/instant

pub type Data {
  Data(total: Int, moved_at: option.Option(instant.Instant))
}

pub type Event {
  Added(amount: Int)
  Tagged(id: tazuna.Id)
  Emptied
}

pub type Caller {
  User
}

pub type Rejection {
  TooBig
}

/// 64 of the first with the model's numbers, more than generate tries for one step.
pub type Mark {
  At(row: Int, column: Int)
  Nowhere
}

pub type Question {
  Whole
  Above(floor: Int)
}

pub type Bounced {
  Bounced
}

pub type Phase {
  Idle
  Filling
  Mailing
}

fn send() -> tazuna.ExternalCommand(Int, Nil, Bounced) {
  tazuna.external_command()
}

fn audit() -> tazuna.ExternalCommand(Int, Nil, Bounced) {
  tazuna.external_command()
}

/// It never rejects, so a run has no error response to take.
fn alert() -> tazuna.ExternalCommand(Int, Nil, tazuna.Never) {
  tazuna.external_command()
}

fn apply(ctx: tazuna.ApplyContext(Data), e: Event) -> Data {
  let r = ctx.data
  case e {
    Added(n) ->
      Data(total: r.total + n, moved_at: case r.total {
        0 -> option.Some(ctx.now)
        _ -> r.moved_at
      })
    Tagged(_) -> r
    Emptied -> Data(total: 0, moved_at: option.None)
  }
}

fn add() -> tazuna.Command(Data, Event, Caller, Int, Rejection) {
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

fn mark() -> tazuna.Command(Data, Event, Caller, Mark, Rejection) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(c: tazuna.CommandContext(Data, Caller, Mark)) {
      case c.payload {
        Nowhere -> Ok([])
        At(row, column) ->
          case row * column == 81 {
            True -> Error(TooBig)
            False -> Ok([Tagged(tazuna.fresh(c.fresh, "mark"))])
          }
      }
    },
    ensures: [],
  )
}

fn total() -> tazuna.Query(Data, Caller, Question, Int) {
  tazuna.query(
    callers: tazuna.outside(User, []),
    validates: [],
    resolve: fn(c: tazuna.QueryContext(Data, Caller, Question)) {
      case c.payload {
        Whole -> c.data.total
        Above(floor) -> c.data.total - floor
      }
    },
  )
}

fn watch() -> tazuna.Machine(Data, Event) {
  tazuna.machine(
    instances: fn(r: Data) {
      case r.total > 0 {
        True -> bag.from_list([0])
        False -> bag.from_list([])
      }
    },
    initial: Idle,
    on: fn(c: tazuna.MachineContext(Data, Int, Phase), e: Event) {
      case c.state, e {
        Idle, Added(_) -> tazuna.Enter(Filling)
        _, _ -> tazuna.Stay
      }
    },
    timers: tazuna.timers(
      due: fn(c: tazuna.TimerContext(Data, Int, Phase)) {
        case c.state, c.data.moved_at {
          Filling, option.Some(moved_at) ->
            option.Some(tazuna.Timer(
              at: instant.add(moved_at, duration.milliseconds(10)),
              enter: Mailing,
            ))
          _, _ -> option.None
        }
      },
      lateness: tazuna.late_by_at_most(duration.milliseconds(0)),
    ),
    entry: fn(c: tazuna.MachineContext(Data, Int, Phase)) {
      case c.state {
        Mailing -> [
          tazuna.request_external_command(
            command: send(),
            payload: c.data.total,
            on_response: fn(a) {
              case a {
                Ok(Nil) -> [Emptied]
                Error(Bounced) -> []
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

/// The runs seldom reach a total of 10, so few inputs come right after an
/// answer to `audit`, and none reaches 1000, so no run holds one to `alert`.
fn watch_the_total() -> tazuna.Reaction(Data, Event) {
  tazuna.reaction(react: fn(c: tazuna.ReactionContext(Data), _event) {
    let total = c.data.total
    let audit =
      tazuna.request_external_command(
        command: audit(),
        payload: total,
        on_response: fn(_answer) { [] },
      )
    let alert =
      tazuna.request_external_command(
        command: alert(),
        payload: total,
        on_response: fn(_answer) { [] },
      )
    case total > 9, total > 1000 {
      True, True -> [audit, alert]
      True, False -> [audit]
      False, _ -> []
    }
  })
}

fn counter() -> tazuna.Service(Data) {
  tazuna.service(
    name: "counter",
    initial: Data(total: 0, moved_at: option.None),
    apply: apply,
    declarations: [
      tazuna.declare_command(add()),
      tazuna.declare_command(mark()),
      tazuna.declare_query(total()),
    ],
    subscriptions: [],
    machines: [watch()],
    reactions: [watch_the_total()],
    invariants: [tazuna.rule("under_50", fn(r: Data) { r.total < 50 })],
    deadlines: [],
    cascade_limit: 3,
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [
    tazuna.external(name: "mail", declarations: [
      tazuna.declare_external_command(send()),
      tazuna.declare_external_command(audit()),
      tazuna.declare_external_command(alert()),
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
          max_depth: 0,
          max_states: 1,
          advances: [duration.milliseconds(7)],
          values: tazuna.values(
            ints: [2],
            strings: [],
            dates: [],
            outside_ids: 0,
          ),
          except: [
            tazuna.values_for(
              of: tazuna.command_input(mark()),
              values: tazuna.values(
                ints: [2, 3, 4, 5, 6, 7, 8, 9],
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

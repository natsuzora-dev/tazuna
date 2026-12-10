import gleam/option.{type Option, None, Some}
import tazuna.{type CommandContext, type Id, type QueryContext}
import tazuna/bag
import tazuna/calendar.{type Weekday, type YearMonthDay}
import tazuna/date.{type Date, from_epoch_day}
import tazuna/duration
import tazuna/instant.{type Instant}

pub type Records {
  Records(total: Int, moved_at: Option(Instant))
}

pub type Event {
  Added(amount: Int)
  Tagged(id: Id)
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
  ])
}

fn counter() -> tazuna.Service(Records) {
  tazuna.service(
    name: "counter",
    initial: Records(total: 0, moved_at: None),
    apply: apply,
    declarations: [
      tazuna.declare_command(add()),
      tazuna.declare_command(tag()),
      tazuna.declare_query(total()),
      tazuna.declare_query(day()),
    ],
    subscriptions: [],
    machines: [tazuna.any_machine(watch())],
    reactions: [],
    invariants: invariants(),
    deadlines: [],
    cascade: 3,
    scenarios: [basic()],
  )
}

fn apply(ctx: tazuna.ApplyContext(Records), event: Event) -> Records {
  let records = ctx.records
  case event {
    Added(n) ->
      Records(total: records.total + n, moved_at: case records.total {
        0 -> Some(ctx.now)
        _ -> records.moved_at
      })
    Tagged(_) | Pinged -> records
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
      Ok([Added(ctx.input), Tagged(new_tag(ctx.fresh))])
    },
    ensures: [
      tazuna.rule("grows", fn(after: tazuna.After(Records, Caller, Int)) {
        after.records.total > after.ctx.records.total
      }),
    ],
  )
}

fn tag() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Id,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "tag",
    callers: tazuna.outside(User, []),
    accepts: [],
    decide: fn(ctx: CommandContext(Records, Caller, Id)) {
      Ok([Tagged(ctx.input)])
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

/// The engine runs tazuna/calendar on the day number the trace writes.
fn day() -> tazuna.Query(
  Records,
  Caller,
  Date,
  #(YearMonthDay, Weekday),
  tazuna.OutsideOnly,
) {
  tazuna.query(
    name: "day",
    callers: tazuna.outside(User, []),
    accepts: [],
    resolve: fn(ctx: QueryContext(Records, Caller, Date)) {
      #(calendar.year_month_day(ctx.input), calendar.weekday(ctx.input))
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
              at: instant.add(
                moved_at,
                duration.add(duration.milliseconds(4), duration.milliseconds(6)),
              ),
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
    first: {
      use added <- tazuna.step_command_then(
        command: add(),
        caller: User,
        input: 5,
      )
      [
        tazuna.step_command(command: tag(), caller: User, input: new_tag(added)),
      ]
    },
    others: [
      tazuna.step_command(
        command: tag(),
        caller: User,
        input: tazuna.outside_id("id1"),
      ),
      tazuna.step_query(query: total(), caller: User, input: Nil),
      tazuna.step_command(command: add(), caller: User, input: 0),
      tazuna.step_command(command: add(), caller: User, input: 1),
      tazuna.step_wait(for: duration.milliseconds(10)),
      tazuna.step_timer(machine: watch(), key: 0),
      tazuna.step_answer_command(
        command: send(),
        requester: tazuna.from_machine(machine: watch(), key: 0),
        with: Ok(Nil),
      ),
      tazuna.step_query(query: day(), caller: User, input: from_epoch_day(0)),
      tazuna.step_query(query: day(), caller: User, input: from_epoch_day(-1)),
      tazuna.step_query(
        query: day(),
        caller: User,
        input: from_epoch_day(-719_468),
      ),
      tazuna.step_query(
        query: day(),
        caller: User,
        input: from_epoch_day(11_016),
      ),
      tazuna.step_query(
        query: day(),
        caller: User,
        input: from_epoch_day(19_782),
      ),
    ],
  )
}

fn send() -> tazuna.ExternalCommand(Mail, Int, Nil, Nil) {
  tazuna.external_command(name: "send")
}

fn new_tag(fresh: tazuna.Fresh) -> Id {
  tazuna.fresh(fresh, "tag")
}

pub type Mail {
  Mail
}

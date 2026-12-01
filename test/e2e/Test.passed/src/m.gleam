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

fn send() -> tazuna.ExternalCommand(Int, Nil, Nil) {
  tazuna.external_command(name: "send")
}

fn apply(ctx: tazuna.ApplyContext(Records), e: Event) -> Records {
  let r = ctx.records
  case e {
    Added(n) ->
      Records(total: r.total + n, moved_at: case r.total {
        0 -> Some(ctx.now)
        _ -> r.moved_at
      })
    Tagged(_) | Pinged -> r
  }
}

fn add() -> tazuna.Command(Records, Event, Caller, Int, Rejection) {
  tazuna.command(
    name: "add",
    callers: [tazuna.Outside(User)],
    accepts: fn(n: Int) { [#("positive", n > 0)] },
    decide: fn(c: CommandContext(Records, Caller, Int)) {
      use <- tazuna.require(c.input < 100, or: TooBig)
      Ok([Added(c.input), Tagged(tazuna.fresh(c.fresh, 0))])
    },
    ensures: fn(c: CommandContext(Records, Caller, Int), r: Records) {
      [#("grows", r.total > c.records.total)]
    },
  )
}

fn tag() -> tazuna.Command(Records, Event, Caller, Id, Rejection) {
  tazuna.command(
    name: "tag",
    callers: [tazuna.Outside(User)],
    accepts: fn(_id: Id) { [] },
    decide: fn(c: CommandContext(Records, Caller, Id)) { Ok([Tagged(c.input)]) },
    ensures: fn(_c: CommandContext(Records, Caller, Id), _r: Records) { [] },
  )
}

/// The engine runs tazuna/calendar; the trace writes the date's own label beside it.
fn day() -> tazuna.Query(Records, Caller, Date, #(YearMonthDay, Weekday)) {
  tazuna.query(
    name: "day",
    callers: [tazuna.Outside(User)],
    accepts: fn(_d) { [] },
    resolve: fn(c: QueryContext(Records, Caller, Date)) {
      #(calendar.year_month_day(c.input), calendar.weekday(c.input))
    },
  )
}

fn total() -> tazuna.Query(Records, Caller, Nil, Int) {
  tazuna.query(
    name: "total",
    callers: [tazuna.Outside(User)],
    accepts: fn(_n) { [] },
    resolve: fn(c: QueryContext(Records, Caller, Nil)) { c.records.total },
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
    timer: tazuna.timer(
      due: fn(c: tazuna.TimerContext(Records, Int, Phase)) {
        case c.state, c.records.moved_at {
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
    effect: fn(c: tazuna.MachineContext(Records, Int, Phase)) {
      case c.state {
        Pinging ->
          Some(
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
          )
        _ -> None
      }
    },
    invariants: fn(_c: tazuna.MachineContext(Records, Int, Phase)) { [] },
  )
}

fn counter() -> tazuna.Service(Records) {
  tazuna.service(
    name: "counter",
    init: Records(total: 0, moved_at: None),
    apply: apply,
    subscribes: [],
    declares: [
      tazuna.declare_command(add()),
      tazuna.declare_command(tag()),
      tazuna.declare_query(total()),
      tazuna.declare_query(day()),
    ],
    machines: [tazuna.erase_machine(watch())],
    reactions: [],
    invariants: fn(r: Records) { [#("under 50", r.total < 50)] },
    responses: [],
    cascade: 3,
    scenarios: [basic()],
  )
}

fn basic() -> tazuna.Scenario(Records, Event, Caller) {
  tazuna.scenario(name: "basic", steps: [
    {
      use added <- tazuna.step_command_then(
        command: add(),
        caller: User,
        input: 5,
      )
      [
        tazuna.step_command(
          command: tag(),
          caller: User,
          input: tazuna.fresh(added, 0),
        ),
      ]
    },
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
      sender: tazuna.from_machine(machine: watch(), key: 0),
      with: Ok(Nil),
    ),
    tazuna.step_query(query: day(), caller: User, input: from_epoch_day(0)),
    tazuna.step_query(query: day(), caller: User, input: from_epoch_day(-1)),
    tazuna.step_query(
      query: day(),
      caller: User,
      input: from_epoch_day(-719_468),
    ),
    tazuna.step_query(query: day(), caller: User, input: from_epoch_day(11_016)),
    tazuna.step_query(query: day(), caller: User, input: from_epoch_day(19_782)),
  ])
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.erase_service(counter())], externals: [
    tazuna.external(name: "mail", declares: [
      tazuna.declare_external_command(send()),
    ]),
  ])
}

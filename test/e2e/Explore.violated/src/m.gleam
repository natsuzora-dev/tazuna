import gleam/option.{type Option, None, Some}
import tazuna.{type Ctx, type TimerCtx}
import tazuna/duration
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

pub type Records {
  Records(total: Int)
}

pub type Event {
  Added(amount: Int)
}

pub type Caller {
  User
}

fn apply(ctx: tazuna.ApplyCtx(Records), e: Event) -> Records {
  case e {
    Added(n) -> Records(total: ctx.records.total + n)
  }
}

fn add() -> tazuna.Command(Records, Event, Caller, Int, tazuna.Never) {
  tazuna.command(
    name: "add",
    callers: [tazuna.Outside(User)],
    accepts: fn(n: Int) { [#("positive", n > 0)] },
    decide: fn(c: Ctx(Records, Int, Caller)) { Ok([Added(c.input)]) },
    ensures: fn(c: Ctx(Records, Int, Caller), r: Records) {
      [#("grows", r.total > c.records.total)]
    },
  )
}

fn counter() -> tazuna.Service {
  tazuna.service(
    name: "counter",
    init: Records(total: 0),
    apply: apply,
    subscribes: [],
    declares: [tazuna.declare_command(add())],
    machines: [],
    reactions: [],
    invariants: fn(r: Records) { [#("below three", r.total < 3)] },
    responses: [
      tazuna.response(
        name: "acknowledged",
        after: fn(_e: Event) { True },
        then: fn(_t: Event, _e: Event) { False },
        within: duration.milliseconds(1),
        deadline: fn(_r: Records, _e: Event) { None },
      ),
    ],
    cascade: 1,
    scenarios: [],
  )
}

pub type AlarmRecords {
  AlarmRecords(opened: Table(Int, Instant), armed: Table(Int, Instant))
}

pub type AlarmEvent {
  Opened(key: Int)
  Armed(key: Int)
}

pub type AlarmCaller {
  Opener
}

pub type Phase {
  Waiting
  Rang
}

fn alarm_apply(
  ctx: tazuna.ApplyCtx(AlarmRecords),
  e: AlarmEvent,
) -> AlarmRecords {
  let r = ctx.records
  case e {
    Opened(k) -> AlarmRecords(..r, opened: table.insert(r.opened, k, ctx.now))
    Armed(k) ->
      AlarmRecords(
        ..r,
        armed: table.insert(
          r.armed,
          k,
          instant.add(ctx.now, duration.milliseconds(10)),
        ),
      )
  }
}

fn open() -> tazuna.Command(
  AlarmRecords,
  AlarmEvent,
  AlarmCaller,
  Int,
  tazuna.Never,
) {
  tazuna.command(
    name: "open",
    callers: [tazuna.Outside(Opener)],
    accepts: fn(_k: Int) { [] },
    decide: fn(c: Ctx(AlarmRecords, Int, AlarmCaller)) {
      case table.get(c.records.opened, c.input) {
        Some(_) -> Ok([])
        None -> Ok([Opened(c.input)])
      }
    },
    ensures: fn(_c, _r) { [] },
  )
}

/// Arms an opened key more than 50 ms after it was opened, so its alarm, due
/// 50 ms after the opening, is already overdue when it starts waiting.
fn arm() -> tazuna.Command(
  AlarmRecords,
  AlarmEvent,
  AlarmCaller,
  Int,
  tazuna.Never,
) {
  tazuna.command(
    name: "arm",
    callers: [tazuna.Outside(Opener)],
    accepts: fn(_k: Int) { [] },
    decide: fn(c: Ctx(AlarmRecords, Int, AlarmCaller)) {
      case
        table.get(c.records.opened, c.input),
        table.get(c.records.armed, c.input)
      {
        Some(at), None ->
          case
            instant.is_after(c.now, instant.add(at, duration.milliseconds(50)))
          {
            True -> Ok([Armed(c.input)])
            False -> Ok([])
          }
        _, _ -> Ok([])
      }
    },
    ensures: fn(_c, _r) { [] },
  )
}

fn alarm() -> tazuna.Machine(AlarmRecords, AlarmEvent) {
  tazuna.machine(
    name: "alarm",
    instances: fn(r: AlarmRecords) { table.keys(r.armed) },
    initial: Waiting,
    on: fn(_c, _e) { tazuna.Stay },
    timer: fn(c: TimerCtx(Int, Phase, AlarmRecords)) {
      case c.state, table.get(c.records.opened, c.key) {
        Waiting, Some(at) ->
          Some(tazuna.Timer(
            at: instant.add(at, duration.milliseconds(50)),
            enter: Rang,
          ))
        _, _ -> None
      }
    },
    effect: fn(_c) { None },
    invariants: fn(_c) { [] },
  )
}

fn arming_deadline(r: AlarmRecords, trigger: AlarmEvent) -> Option(Instant) {
  case trigger {
    Armed(k) -> table.get(r.armed, k)
    Opened(_) -> None
  }
}

fn alarms() -> tazuna.Service {
  tazuna.service(
    name: "alarms",
    init: AlarmRecords(opened: table.new(), armed: table.new()),
    apply: alarm_apply,
    subscribes: [],
    declares: [tazuna.declare_command(open()), tazuna.declare_command(arm())],
    machines: [alarm()],
    reactions: [],
    invariants: fn(_r: AlarmRecords) { [] },
    responses: [
      tazuna.response(
        name: "nothing answers an arming",
        after: fn(e: AlarmEvent) {
          case e {
            Armed(_) -> True
            Opened(_) -> False
          }
        },
        then: fn(_t: AlarmEvent, _e: AlarmEvent) { False },
        within: duration.milliseconds(10),
        deadline: arming_deadline,
      ),
    ],
    cascade: 1,
    scenarios: [],
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [counter(), alarms()], externals: [])
}

pub fn model() -> tazuna.Model {
  tazuna.model(resource_limit: 50_000_000, scopes: [
    tazuna.scope(
      service: counter(),
      creates: [],
      others_at_most: 1,
      steps: 3,
      explore_depth: 3,
      explore_states: 100,
      waits: [duration.milliseconds(5)],
      values: [
        tazuna.values(of: tazuna.declare_command(add()), ints: [1], strings: []),
      ],
    ),
    tazuna.scope(
      service: alarms(),
      creates: [
        tazuna.create(table: fn(r: AlarmRecords) { r.opened }, at_most: 1),
        tazuna.create(table: fn(r: AlarmRecords) { r.armed }, at_most: 1),
      ],
      others_at_most: 1,
      steps: 5,
      explore_depth: 6,
      explore_states: 1000,
      waits: [duration.milliseconds(60)],
      values: [
        tazuna.values(
          of: tazuna.declare_command(open()),
          ints: [1],
          strings: [],
        ),
        tazuna.values(of: tazuna.declare_command(arm()), ints: [1], strings: []),
      ],
    ),
  ])
}

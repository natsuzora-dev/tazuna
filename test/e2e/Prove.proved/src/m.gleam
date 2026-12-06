import gleam/option.{type Option, None, Some}
import tazuna.{type CommandContext, type Id, type TimerContext}
import tazuna/calendar.{
  December, February, March, Thursday, Wednesday, YearMonthDay,
}
import tazuna/date.{type Date, from_epoch_day}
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

/// Two `mark`s waiting together commute only with the counters they make swapped: `last` holds the second one's id.
pub type MarkRecords {
  MarkRecords(last: Option(Id))
}

pub type MarkEvent {
  Went
  Marked(id: Id)
}

pub type JobRecords {
  JobRecords(queued: Table(Int, Instant))
}

pub type JobEvent {
  Queued(key: Int)
  Ran(key: Int)
}

pub type JobCaller {
  Scheduler
}

pub type JobPhase {
  Due
  Running
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [
      tazuna.any_service(counter()),
      tazuna.any_service(marks()),
      tazuna.any_service(calendar_checks()),
      tazuna.any_service(jobs()),
    ],
    externals: [],
  )
}

pub fn model() -> tazuna.Model {
  tazuna.model(resource_limit: 50_000_000, budgets: [], scopes: [
    tazuna.scope(
      service: counter(),
      bounds: tazuna.bounds(at_most: 1, except: []),
      explore: tazuna.explore(
        depth: 0,
        states: 1,
        items_at_most: 1,
        waits: [],
        values: [],
      ),
      search: tazuna.search(steps: 5),
    ),
    tazuna.scope(
      service: marks(),
      bounds: tazuna.bounds(at_most: 2, except: []),
      explore: tazuna.explore(
        depth: 0,
        states: 1,
        items_at_most: 2,
        waits: [],
        values: [],
      ),
      search: tazuna.search(steps: 3),
    ),
    tazuna.scope(
      service: jobs(),
      bounds: tazuna.bounds(at_most: 1, except: [
        tazuna.bound(
          of: tazuna.table_field(fn(records: JobRecords) { records.queued }),
          at_most: 1,
        ),
      ]),
      explore: tazuna.explore(
        depth: 0,
        states: 1,
        items_at_most: 1,
        waits: [],
        values: [],
      ),
      search: tazuna.search(steps: 1),
    ),
    tazuna.scope(
      service: calendar_checks(),
      bounds: tazuna.bounds(at_most: 1, except: []),
      explore: tazuna.explore(
        depth: 0,
        states: 1,
        items_at_most: 1,
        waits: [],
        values: [],
      ),
      search: tazuna.search(steps: 1),
    ),
  ])
}

fn counter() -> tazuna.Service(Records) {
  tazuna.service(
    name: "counter",
    initial: Records(total: 0),
    apply: apply,
    declarations: [tazuna.declare_command(add())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: fn(records: Records) { [#("not negative", records.total >= 0)] },
    responses: [
      tazuna.response(
        name: "an add shows its own amount",
        after: fn(_event) { True },
        then: fn(trigger, event) { trigger == event },
        within: duration.milliseconds(0),
        deadline: fn(_records: Records, _trigger: Event) { None },
      ),
    ],
    cascade: 1,
    scenarios: [],
  )
}

fn apply(ctx: tazuna.ApplyContext(Records), event: Event) -> Records {
  let records = ctx.records
  case event {
    Added(n) -> Records(total: records.total + n)
  }
}

fn add() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "add",
    callers: tazuna.outside([User]),
    accepts: fn(n: Int) { [#("positive", n > 0)] },
    decide: fn(ctx: CommandContext(Records, Caller, Int)) {
      Ok([Added(ctx.input)])
    },
    ensures: fn(ctx: CommandContext(Records, Caller, Int), records: Records) {
      [#("grows ≥ 1", records.total > ctx.records.total)]
    },
  )
}

fn marks() -> tazuna.Service(MarkRecords) {
  tazuna.service(
    name: "marks",
    initial: MarkRecords(last: None),
    apply: apply_mark,
    declarations: [tazuna.declare_command(go()), tazuna.declare_command(mark())],
    subscriptions: [],
    machines: [],
    reactions: [twice()],
    invariants: fn(_records: MarkRecords) { [] },
    responses: [],
    cascade: 2,
    scenarios: [],
  )
}

fn apply_mark(
  ctx: tazuna.ApplyContext(MarkRecords),
  event: MarkEvent,
) -> MarkRecords {
  case event {
    Went -> ctx.records
    Marked(id) -> MarkRecords(last: Some(id))
  }
}

fn go() -> tazuna.Command(
  MarkRecords,
  MarkEvent,
  Caller,
  Nil,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "go",
    callers: tazuna.outside([User]),
    accepts: fn(_n: Nil) { [] },
    decide: fn(_ctx: CommandContext(MarkRecords, Caller, Nil)) { Ok([Went]) },
    ensures: fn(
      _ctx: CommandContext(MarkRecords, Caller, Nil),
      _records: MarkRecords,
    ) {
      []
    },
  )
}

fn mark() -> tazuna.Command(
  MarkRecords,
  MarkEvent,
  Caller,
  Nil,
  tazuna.Never,
  tazuna.Sendable,
) {
  tazuna.command(
    name: "mark",
    callers: tazuna.outside_and_own([User]),
    accepts: fn(_n: Nil) { [] },
    decide: fn(ctx: CommandContext(MarkRecords, Caller, Nil)) {
      Ok([Marked(tazuna.fresh(ctx.fresh, "mark"))])
    },
    ensures: fn(
      _ctx: CommandContext(MarkRecords, Caller, Nil),
      _records: MarkRecords,
    ) {
      []
    },
  )
}

fn twice() -> tazuna.Reaction(MarkRecords, MarkEvent) {
  tazuna.reaction(
    name: "twice",
    react: fn(_ctx: tazuna.ReactionContext(MarkRecords), event: MarkEvent) {
      case event {
        Went -> [send_mark(), send_mark()]
        Marked(_) -> []
      }
    },
  )
}

fn send_mark() -> tazuna.Effect(MarkEvent) {
  tazuna.send_command(command: mark(), input: Nil, on_answer: fn(_answer) { [] })
}

fn calendar_checks() -> tazuna.Service(Records) {
  tazuna.service(
    name: "calendar",
    initial: Records(total: 0),
    apply: apply,
    declarations: [tazuna.declare_command(check())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: fn(_records: Records) { [] },
    responses: [],
    cascade: 1,
    scenarios: [],
  )
}

/// tazuna/calendar on known dates, and on every date.
fn check() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Date,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "check",
    callers: tazuna.outside([User]),
    accepts: fn(_input: Date) { [] },
    decide: fn(_ctx: CommandContext(Records, Caller, Date)) { Ok([Added(0)]) },
    ensures: fn(ctx: CommandContext(Records, Caller, Date), _records: Records) {
      let d = ctx.input
      [
        #(
          "1970-01-01 is a Thursday",
          calendar.weekday(from_epoch_day(0)) == Thursday,
        ),
        #(
          "the day before is 1969-12-31, a Wednesday",
          calendar.year_month_day(from_epoch_day(-1))
            == YearMonthDay(1969, December, 31)
            && calendar.weekday(from_epoch_day(-1)) == Wednesday,
        ),
        #(
          "day -719468 is 0000-03-01",
          calendar.year_month_day(from_epoch_day(-719_468))
            == YearMonthDay(0, March, 1),
        ),
        #(
          "2000-02-29 is day 11016",
          calendar.date(2000, February, 29) == Some(from_epoch_day(11_016)),
        ),
        #("1900-02-29 is no date", calendar.date(1900, February, 29) == None),
        #(
          "2024-01-31 plus a month clamped is 2024-02-29",
          calendar.add_months_clamped(from_epoch_day(19_753), 1)
            == from_epoch_day(19_782),
        ),
        #(
          "2024-01-31 plus a month exact is no date",
          calendar.add_months_exact(from_epoch_day(19_753), 1) == None,
        ),
        #(
          "2024-03-31 minus a month clamped is 2024-02-29",
          calendar.add_months_clamped(from_epoch_day(19_813), -1)
            == from_epoch_day(19_782),
        ),
        #(
          "a week later is the same weekday",
          calendar.weekday(date.add_days(d, 7)) == calendar.weekday(d),
        ),
      ]
    },
  )
}

fn jobs() -> tazuna.Service(JobRecords) {
  tazuna.service(
    name: "jobs",
    initial: JobRecords(queued: table.new()),
    apply: job_apply,
    declarations: [
      tazuna.declare_command(queue()),
      tazuna.declare_command(run()),
    ],
    subscriptions: [],
    machines: [tazuna.any_machine(runner())],
    reactions: [],
    invariants: fn(_records: JobRecords) { [] },
    responses: [],
    cascade: 1,
    scenarios: [],
  )
}

fn job_apply(
  ctx: tazuna.ApplyContext(JobRecords),
  event: JobEvent,
) -> JobRecords {
  case event {
    Queued(k) ->
      JobRecords(queued: table.insert(ctx.records.queued, k, ctx.now))
    Ran(k) -> JobRecords(queued: table.delete(ctx.records.queued, k))
  }
}

fn queue() -> tazuna.Command(
  JobRecords,
  JobEvent,
  JobCaller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "queue",
    callers: tazuna.outside([Scheduler]),
    accepts: fn(_k: Int) { [] },
    decide: fn(ctx: CommandContext(JobRecords, JobCaller, Int)) {
      case table.size(ctx.records.queued) {
        0 -> Ok([Queued(ctx.input)])
        _ -> Ok([])
      }
    },
    ensures: fn(_ctx, _records) { [] },
  )
}

fn run() -> tazuna.Command(
  JobRecords,
  JobEvent,
  JobCaller,
  Int,
  tazuna.Never,
  tazuna.Sendable,
) {
  tazuna.command(
    name: "run",
    callers: tazuna.own(),
    accepts: fn(_k: Int) { [] },
    decide: fn(ctx: CommandContext(JobRecords, JobCaller, Int)) {
      Ok([Ran(ctx.input)])
    },
    ensures: fn(_ctx, _records) { [] },
  )
}

/// Runs a job 10 ms after it is queued, at most 5 ms late, so no job waits
/// past 15 ms: the invariant holds only because the machine states its bound.
fn runner() -> tazuna.Machine(JobRecords, JobEvent, Int, JobPhase) {
  tazuna.machine(
    name: "runner",
    instances: fn(records: JobRecords) { table.keys(records.queued) },
    initial: Due,
    on: fn(_ctx, _event) { tazuna.Stay },
    timers: tazuna.timers(
      due: fn(ctx: TimerContext(JobRecords, Int, JobPhase)) {
        case ctx.state, table.get(ctx.records.queued, ctx.key) {
          Due, Ok(at) ->
            Some(tazuna.Timer(
              at: instant.add(at, duration.milliseconds(10)),
              enter: Running,
            ))
          _, _ -> None
        }
      },
      firing: tazuna.late_by_at_most(duration.milliseconds(5)),
    ),
    effect: fn(ctx: tazuna.MachineContext(JobRecords, Int, JobPhase)) {
      case ctx.state {
        Running -> [
          tazuna.send_command(
            command: run(),
            input: ctx.key,
            on_answer: fn(_answer) { [] },
          ),
        ]
        Due -> []
      }
    },
    invariants: fn(ctx: tazuna.MachineContext(JobRecords, Int, JobPhase)) {
      [
        #(
          "a due job waits at most 15 ms",
          case ctx.state, table.get(ctx.records.queued, ctx.key) {
            Due, Ok(at) ->
              !instant.is_after(
                ctx.now,
                instant.add(
                  at,
                  duration.add(
                    duration.milliseconds(10),
                    duration.milliseconds(5),
                  ),
                ),
              )
            _, _ -> True
          },
        ),
      ]
    },
  )
}

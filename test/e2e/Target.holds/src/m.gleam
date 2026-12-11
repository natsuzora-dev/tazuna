import gleam/option
import tazuna
import tazuna/calendar
import tazuna/date
import tazuna/duration
import tazuna/instant
import tazuna/table

pub type Records {
  Records(total: Int)
}

pub type Event {
  Added(amount: Int)
}

pub type Caller {
  User
}

pub type JobRecords {
  JobRecords(queued: table.Table(Int, instant.Instant))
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
      tazuna.any_service(calendar_checks()),
      tazuna.any_service(jobs()),
    ],
    externals: [],
  )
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
          values: [],
        ),
        search: tazuna.search(steps: 5),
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
          values: [
            tazuna.values(
              of: tazuna.command_input(queue()),
              ints: [1],
              strings: [],
              dates: [],
              outside_ids: 0,
            ),
          ],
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
          values: [
            tazuna.values(
              of: tazuna.command_input(check()),
              ints: [],
              strings: [],
              dates: [date.from_epoch_day(1)],
              outside_ids: 0,
            ),
          ],
        ),
        search: tazuna.search(steps: 1),
      ),
    ],
  )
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
    invariants: [
      tazuna.rule("not negative", fn(records: Records) { records.total >= 0 }),
    ],
    deadlines: [
      tazuna.deadline(
        name: "an add shows its own amount",
        after: fn(_event) { True },
        then: fn(trigger, event) { trigger == event },
        within: duration.milliseconds(0),
        at: fn(_records: Records, _trigger: Event) { option.None },
      ),
    ],
    cascade: 1,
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
    callers: tazuna.outside(User, []),
    accepts: [tazuna.rule("positive", fn(n: Int) { n > 0 })],
    decide: fn(ctx: tazuna.CommandContext(Records, Caller, Int)) {
      Ok([Added(ctx.input)])
    },
    ensures: [
      tazuna.rule("grows ≥ 1", fn(after: tazuna.After(Records, Caller, Int)) {
        after.records.total > after.ctx.records.total
      }),
    ],
  )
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
    invariants: [],
    deadlines: [],
    cascade: 1,
  )
}

/// tazuna/calendar on known dates, and on every date.
fn check() -> tazuna.Command(
  Records,
  Event,
  Caller,
  date.Date,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "check",
    callers: tazuna.outside(User, []),
    accepts: [],
    decide: fn(_ctx: tazuna.CommandContext(Records, Caller, date.Date)) {
      Ok([Added(0)])
    },
    ensures: [
      tazuna.rule(
        "1970-01-01 is a Thursday",
        fn(_after: tazuna.After(Records, Caller, date.Date)) {
          calendar.weekday(date.from_epoch_day(0)) == calendar.Thursday
        },
      ),
      tazuna.rule(
        "the day before is 1969-12-31, a Wednesday",
        fn(_after: tazuna.After(Records, Caller, date.Date)) {
          calendar.year_month_day(date.from_epoch_day(-1))
          == calendar.YearMonthDay(1969, calendar.December, 31)
          && calendar.weekday(date.from_epoch_day(-1)) == calendar.Wednesday
        },
      ),
      tazuna.rule(
        "day -719468 is 0000-03-01",
        fn(_after: tazuna.After(Records, Caller, date.Date)) {
          calendar.year_month_day(date.from_epoch_day(-719_468))
          == calendar.YearMonthDay(0, calendar.March, 1)
        },
      ),
      tazuna.rule(
        "2000-02-29 is day 11016",
        fn(_after: tazuna.After(Records, Caller, date.Date)) {
          calendar.date(2000, calendar.February, 29)
          == option.Some(date.from_epoch_day(11_016))
        },
      ),
      tazuna.rule(
        "1900-02-29 is no date",
        fn(_after: tazuna.After(Records, Caller, date.Date)) {
          calendar.date(1900, calendar.February, 29) == option.None
        },
      ),
      tazuna.rule(
        "2024-01-31 plus a month clamped is 2024-02-29",
        fn(_after: tazuna.After(Records, Caller, date.Date)) {
          calendar.add_months_clamped(date.from_epoch_day(19_753), 1)
          == date.from_epoch_day(19_782)
        },
      ),
      tazuna.rule(
        "2024-01-31 plus a month exact is no date",
        fn(_after: tazuna.After(Records, Caller, date.Date)) {
          calendar.add_months_exact(date.from_epoch_day(19_753), 1)
          == option.None
        },
      ),
      tazuna.rule(
        "2024-03-31 minus a month clamped is 2024-02-29",
        fn(_after: tazuna.After(Records, Caller, date.Date)) {
          calendar.add_months_clamped(date.from_epoch_day(19_813), -1)
          == date.from_epoch_day(19_782)
        },
      ),
      tazuna.rule(
        "a week later is the same weekday",
        fn(after: tazuna.After(Records, Caller, date.Date)) {
          let d = after.ctx.input
          calendar.weekday(date.add_days(d, 7)) == calendar.weekday(d)
        },
      ),
    ],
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
    invariants: [],
    deadlines: [],
    cascade: 1,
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
    callers: tazuna.outside(Scheduler, []),
    accepts: [],
    decide: fn(ctx: tazuna.CommandContext(JobRecords, JobCaller, Int)) {
      case table.size(ctx.records.queued) {
        0 -> Ok([Queued(ctx.input)])
        _ -> Ok([])
      }
    },
    ensures: [],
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
    accepts: [],
    decide: fn(ctx: tazuna.CommandContext(JobRecords, JobCaller, Int)) {
      Ok([Ran(ctx.input)])
    },
    ensures: [],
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
      due: fn(ctx: tazuna.TimerContext(JobRecords, Int, JobPhase)) {
        case ctx.state, table.get(ctx.records.queued, ctx.key) {
          Due, Ok(at) ->
            option.Some(tazuna.Timer(
              at: instant.add(at, duration.milliseconds(10)),
              enter: Running,
            ))
          _, _ -> option.None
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
    invariants: [
      tazuna.rule(
        "a due job waits at most 15 ms",
        fn(ctx: tazuna.MachineContext(JobRecords, Int, JobPhase)) {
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
          }
        },
      ),
    ],
  )
}

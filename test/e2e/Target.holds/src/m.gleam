import gleam/option
import tazuna
import tazuna/calendar
import tazuna/date
import tazuna/duration
import tazuna/instant
import tazuna/table

pub type Data {
  Data(total: Int)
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
          values: [],
        ),
        search: tazuna.search(max_steps: 5),
      ),
      tazuna.scope(
        service: jobs(),
        bounds: tazuna.bounds(max_items: 1, except: [
          tazuna.bound(
            of: tazuna.table_field(fn(data: JobRecords) { data.queued }),
            max_items: 1,
          ),
        ]),
        explore: tazuna.explore(
          max_depth: 0,
          max_states: 1,
          items_at_most: 1,
          advances: [],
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
        search: tazuna.search(max_steps: 1),
      ),
      tazuna.scope(
        service: calendar_checks(),
        bounds: tazuna.bounds(max_items: 1, except: []),
        explore: tazuna.explore(
          max_depth: 0,
          max_states: 1,
          items_at_most: 1,
          advances: [],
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
        search: tazuna.search(max_steps: 1),
      ),
    ],
  )
}

fn counter() -> tazuna.Service(Data) {
  tazuna.service(
    name: "counter",
    initial: Data(total: 0),
    apply: apply,
    declarations: [tazuna.declare_command(add())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [
      tazuna.rule("not_negative", fn(data: Data) { data.total >= 0 }),
    ],
    deadlines: [
      tazuna.deadline(
        name: "an_add_shows_its_own_amount",
        after: fn(_event) { True },
        then: fn(trigger, event) { trigger == event },
        within: duration.milliseconds(0),
        at: fn(_data: Data, _trigger: Event) { option.None },
      ),
    ],
    cascade_limit: 1,
  )
}

fn apply(ctx: tazuna.ApplyContext(Data), event: Event) -> Data {
  let data = ctx.data
  case event {
    Added(n) -> Data(total: data.total + n)
  }
}

fn add() -> tazuna.Command(
  Data,
  Event,
  Caller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [tazuna.rule("positive", fn(n: Int) { n > 0 })],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, Int)) {
      Ok([Added(ctx.payload)])
    },
    ensures: [
      tazuna.rule(
        "grows_by_1_or_more",
        fn(after: tazuna.After(Data, Caller, Int)) {
          after.data.total > after.ctx.data.total
        },
      ),
    ],
  )
}

fn calendar_checks() -> tazuna.Service(Data) {
  tazuna.service(
    name: "calendar",
    initial: Data(total: 0),
    apply: apply,
    declarations: [tazuna.declare_command(check())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade_limit: 1,
  )
}

/// tazuna/calendar on known dates, and on every date.
fn check() -> tazuna.Command(
  Data,
  Event,
  Caller,
  date.Date,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(_ctx: tazuna.CommandContext(Data, Caller, date.Date)) {
      Ok([Added(0)])
    },
    ensures: [
      tazuna.rule(
        "thursday_1970_01_01",
        fn(_after: tazuna.After(Data, Caller, date.Date)) {
          calendar.weekday(date.from_epoch_day(0)) == calendar.Thursday
        },
      ),
      tazuna.rule(
        "the_day_before_is_1969_12_31_a_wednesday",
        fn(_after: tazuna.After(Data, Caller, date.Date)) {
          calendar.year_month_day(date.from_epoch_day(-1))
          == calendar.YearMonthDay(1969, calendar.December, 31)
          && calendar.weekday(date.from_epoch_day(-1)) == calendar.Wednesday
        },
      ),
      tazuna.rule(
        "day_minus_719468_is_0000_03_01",
        fn(_after: tazuna.After(Data, Caller, date.Date)) {
          calendar.year_month_day(date.from_epoch_day(-719_468))
          == calendar.YearMonthDay(0, calendar.March, 1)
        },
      ),
      tazuna.rule(
        "day_11016_is_2000_02_29",
        fn(_after: tazuna.After(Data, Caller, date.Date)) {
          calendar.date(2000, calendar.February, 29)
          == option.Some(date.from_epoch_day(11_016))
        },
      ),
      tazuna.rule(
        "no_date_1900_02_29",
        fn(_after: tazuna.After(Data, Caller, date.Date)) {
          calendar.date(1900, calendar.February, 29) == option.None
        },
      ),
      tazuna.rule(
        "clamped_month_after_2024_01_31_is_2024_02_29",
        fn(_after: tazuna.After(Data, Caller, date.Date)) {
          calendar.add_months_clamped(date.from_epoch_day(19_753), 1)
          == date.from_epoch_day(19_782)
        },
      ),
      tazuna.rule(
        "exact_month_after_2024_01_31_is_no_date",
        fn(_after: tazuna.After(Data, Caller, date.Date)) {
          calendar.add_months_exact(date.from_epoch_day(19_753), 1)
          == option.None
        },
      ),
      tazuna.rule(
        "clamped_month_before_2024_03_31_is_2024_02_29",
        fn(_after: tazuna.After(Data, Caller, date.Date)) {
          calendar.add_months_clamped(date.from_epoch_day(19_813), -1)
          == date.from_epoch_day(19_782)
        },
      ),
      tazuna.rule(
        "a_week_later_is_the_same_weekday",
        fn(after: tazuna.After(Data, Caller, date.Date)) {
          let d = after.ctx.payload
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
    cascade_limit: 1,
  )
}

fn job_apply(
  ctx: tazuna.ApplyContext(JobRecords),
  event: JobEvent,
) -> JobRecords {
  case event {
    Queued(k) -> JobRecords(queued: table.insert(ctx.data.queued, k, ctx.now))
    Ran(k) -> JobRecords(queued: table.delete(ctx.data.queued, k))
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
    callers: tazuna.outside(Scheduler, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(JobRecords, JobCaller, Int)) {
      case table.size(ctx.data.queued) {
        0 -> Ok([Queued(ctx.payload)])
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
  tazuna.OwnAllowed,
) {
  tazuna.command(
    callers: tazuna.own(),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(JobRecords, JobCaller, Int)) {
      Ok([Ran(ctx.payload)])
    },
    ensures: [],
  )
}

/// Runs a job 10 ms after it is queued, at most 5 ms late, so no job waits
/// past 15 ms: the invariant holds only because the machine states its bound.
fn runner() -> tazuna.Machine(JobRecords, JobEvent, Int, JobPhase) {
  tazuna.machine(
    name: "runner",
    instances: fn(data: JobRecords) { table.keys(data.queued) },
    initial: Due,
    on: fn(_ctx, _event) { tazuna.Stay },
    timers: tazuna.timers(
      due: fn(ctx: tazuna.TimerContext(JobRecords, Int, JobPhase)) {
        case ctx.state, table.get(ctx.data.queued, ctx.key) {
          Due, Ok(at) ->
            option.Some(tazuna.Timer(
              at: instant.add(at, duration.milliseconds(10)),
              enter: Running,
            ))
          _, _ -> option.None
        }
      },
      lateness: tazuna.late_by_at_most(duration.milliseconds(5)),
    ),
    entry: fn(ctx: tazuna.MachineContext(JobRecords, Int, JobPhase)) {
      case ctx.state {
        Running -> [
          tazuna.request_command(
            command: run(),
            payload: ctx.key,
            on_response: fn(_response) { [] },
          ),
        ]
        Due -> []
      }
    },
    invariants: [
      tazuna.rule(
        "a_due_job_waits_at_most_15_ms",
        fn(ctx: tazuna.MachineContext(JobRecords, Int, JobPhase)) {
          case ctx.state, table.get(ctx.data.queued, ctx.key) {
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

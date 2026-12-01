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

fn apply(ctx: tazuna.ApplyContext(Records), e: Event) -> Records {
  let r = ctx.records
  case e {
    Added(n) -> Records(total: r.total + n)
  }
}

fn add() -> tazuna.Command(Records, Event, Caller, Int, tazuna.Never) {
  tazuna.command(
    name: "add",
    callers: [tazuna.Outside(User)],
    accepts: fn(n: Int) { [#("positive", n > 0)] },
    decide: fn(c: CommandContext(Records, Caller, Int)) { Ok([Added(c.input)]) },
    ensures: fn(c: CommandContext(Records, Caller, Int), r: Records) {
      [#("grows ≥ 1", r.total > c.records.total)]
    },
  )
}

fn counter() -> tazuna.Service(Records) {
  tazuna.service(
    name: "counter",
    init: Records(total: 0),
    apply: apply,
    subscribes: [],
    declares: [tazuna.declare_command(add())],
    machines: [],
    reactions: [],
    invariants: fn(r: Records) { [#("not negative", r.total >= 0)] },
    responses: [
      tazuna.response(
        name: "an add shows its own amount",
        after: fn(_e) { True },
        then: fn(trigger, e) { trigger == e },
        within: duration.milliseconds(0),
        deadline: fn(_r: Records, _trigger: Event) { None },
      ),
    ],
    cascade: 1,
    scenarios: [],
  )
}

/// Two `mark`s waiting together commute only with the counters they make swapped: `last` holds the second one's id.
pub type MarkRecords {
  MarkRecords(last: Option(Id))
}

pub type MarkEvent {
  Went
  Marked(id: Id)
}

fn apply_mark(
  ctx: tazuna.ApplyContext(MarkRecords),
  e: MarkEvent,
) -> MarkRecords {
  case e {
    Went -> ctx.records
    Marked(id) -> MarkRecords(last: Some(id))
  }
}

fn go() -> tazuna.Command(MarkRecords, MarkEvent, Caller, Nil, tazuna.Never) {
  tazuna.command(
    name: "go",
    callers: [tazuna.Outside(User)],
    accepts: fn(_n: Nil) { [] },
    decide: fn(_c: CommandContext(MarkRecords, Caller, Nil)) { Ok([Went]) },
    ensures: fn(_c: CommandContext(MarkRecords, Caller, Nil), _r: MarkRecords) {
      []
    },
  )
}

fn mark() -> tazuna.Command(MarkRecords, MarkEvent, Caller, Nil, tazuna.Never) {
  tazuna.command(
    name: "mark",
    callers: [tazuna.Outside(User), tazuna.Own],
    accepts: fn(_n: Nil) { [] },
    decide: fn(c: CommandContext(MarkRecords, Caller, Nil)) {
      Ok([Marked(tazuna.fresh(c.fresh, 0))])
    },
    ensures: fn(_c: CommandContext(MarkRecords, Caller, Nil), _r: MarkRecords) {
      []
    },
  )
}

fn twice() -> tazuna.Reaction(MarkRecords, MarkEvent) {
  tazuna.reaction(
    name: "twice",
    react: fn(_c: tazuna.ReactionContext(MarkRecords), e: MarkEvent) {
      case e {
        Went -> [send_mark(), send_mark()]
        Marked(_) -> []
      }
    },
  )
}

fn send_mark() -> tazuna.Effect(MarkEvent) {
  tazuna.send_command(command: mark(), input: Nil, on_answer: fn(_a) { [] })
}

fn marks() -> tazuna.Service(MarkRecords) {
  tazuna.service(
    name: "marks",
    init: MarkRecords(last: None),
    apply: apply_mark,
    subscribes: [],
    declares: [tazuna.declare_command(go()), tazuna.declare_command(mark())],
    machines: [],
    reactions: [twice()],
    invariants: fn(_r: MarkRecords) { [] },
    responses: [],
    cascade: 2,
    scenarios: [],
  )
}

/// tazuna/calendar on known dates, and on every date.
fn check() -> tazuna.Command(Records, Event, Caller, Date, tazuna.Never) {
  tazuna.command(
    name: "check",
    callers: [tazuna.Outside(User)],
    accepts: fn(_input: Date) { [] },
    decide: fn(_c: CommandContext(Records, Caller, Date)) { Ok([Added(0)]) },
    ensures: fn(c: CommandContext(Records, Caller, Date), _r: Records) {
      let d = c.input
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

fn calendar_checks() -> tazuna.Service(Records) {
  tazuna.service(
    name: "calendar",
    init: Records(total: 0),
    apply: apply,
    subscribes: [],
    declares: [tazuna.declare_command(check())],
    machines: [],
    reactions: [],
    invariants: fn(_r: Records) { [] },
    responses: [],
    cascade: 1,
    scenarios: [],
  )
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

fn job_apply(ctx: tazuna.ApplyContext(JobRecords), e: JobEvent) -> JobRecords {
  case e {
    Queued(k) ->
      JobRecords(queued: table.insert(ctx.records.queued, k, ctx.now))
    Ran(k) -> JobRecords(queued: table.remove(ctx.records.queued, k))
  }
}

fn queue() -> tazuna.Command(JobRecords, JobEvent, JobCaller, Int, tazuna.Never) {
  tazuna.command(
    name: "queue",
    callers: [tazuna.Outside(Scheduler)],
    accepts: fn(_k: Int) { [] },
    decide: fn(c: CommandContext(JobRecords, JobCaller, Int)) {
      case table.size(c.records.queued) {
        0 -> Ok([Queued(c.input)])
        _ -> Ok([])
      }
    },
    ensures: fn(_c, _r) { [] },
  )
}

fn run() -> tazuna.Command(JobRecords, JobEvent, JobCaller, Int, tazuna.Never) {
  tazuna.command(
    name: "run",
    callers: [tazuna.Own],
    accepts: fn(_k: Int) { [] },
    decide: fn(c: CommandContext(JobRecords, JobCaller, Int)) {
      Ok([Ran(c.input)])
    },
    ensures: fn(_c, _r) { [] },
  )
}

/// Runs a job 10 ms after it is queued, at most 5 ms late, so no job waits
/// past 15 ms: the invariant holds only because the machine states its bound.
fn runner() -> tazuna.Machine(JobRecords, JobEvent, Int, JobPhase) {
  tazuna.machine(
    name: "runner",
    instances: fn(r: JobRecords) { table.keys(r.queued) },
    initial: Due,
    on: fn(_c, _e) { tazuna.Stay },
    timer: tazuna.timer(
      due: fn(c: TimerContext(JobRecords, Int, JobPhase)) {
        case c.state, table.get(c.records.queued, c.key) {
          Due, Some(at) ->
            Some(tazuna.Timer(
              at: instant.add(at, duration.milliseconds(10)),
              enter: Running,
            ))
          _, _ -> None
        }
      },
      firing: tazuna.late_by_at_most(duration.milliseconds(5)),
    ),
    effect: fn(c: tazuna.MachineContext(JobRecords, Int, JobPhase)) {
      case c.state {
        Running ->
          Some(
            tazuna.send_command(command: run(), input: c.key, on_answer: fn(_a) {
              []
            }),
          )
        Due -> None
      }
    },
    invariants: fn(c: tazuna.MachineContext(JobRecords, Int, JobPhase)) {
      [
        #(
          "a due job waits at most 15 ms",
          case c.state, table.get(c.records.queued, c.key) {
            Due, Some(at) ->
              !instant.is_after(
                c.now,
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

fn jobs() -> tazuna.Service(JobRecords) {
  tazuna.service(
    name: "jobs",
    init: JobRecords(queued: table.new()),
    apply: job_apply,
    subscribes: [],
    declares: [tazuna.declare_command(queue()), tazuna.declare_command(run())],
    machines: [tazuna.erase_machine(runner())],
    reactions: [],
    invariants: fn(_r: JobRecords) { [] },
    responses: [],
    cascade: 1,
    scenarios: [],
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [
      tazuna.erase_service(counter()),
      tazuna.erase_service(marks()),
      tazuna.erase_service(calendar_checks()),
      tazuna.erase_service(jobs()),
    ],
    externals: [],
  )
}

pub fn model() -> tazuna.Model {
  tazuna.model(resource_limit: 50_000_000, budgets: [], scopes: [
    tazuna.scope(
      service: counter(),
      creates: [],
      others_at_most: 1,
      steps: 5,
      explore_depth: 0,
      explore_states: 1,
      waits: [],
      values: [],
    ),
    tazuna.scope(
      service: marks(),
      creates: [],
      others_at_most: 2,
      steps: 3,
      explore_depth: 0,
      explore_states: 1,
      waits: [],
      values: [],
    ),
    tazuna.scope(
      service: jobs(),
      creates: [
        tazuna.create(table: fn(r: JobRecords) { r.queued }, at_most: 1),
      ],
      others_at_most: 1,
      steps: 1,
      explore_depth: 0,
      explore_states: 1,
      waits: [],
      values: [],
    ),
    tazuna.scope(
      service: calendar_checks(),
      creates: [],
      others_at_most: 1,
      steps: 1,
      explore_depth: 0,
      explore_states: 1,
      waits: [],
      values: [],
    ),
  ])
}

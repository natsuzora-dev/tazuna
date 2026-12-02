import gleam/option.{type Option, None, Some}
import tazuna.{type CommandContext, type Id}
import tazuna/calendar.{
  December, February, March, Thursday, Wednesday, YearMonthDay,
}
import tazuna/date.{type Date, from_epoch_day}
import tazuna/duration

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

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [
      tazuna.erase_service(counter()),
      tazuna.erase_service(marks()),
      tazuna.erase_service(calendar_checks()),
    ],
    externals: [],
  )
}

pub fn model() -> tazuna.Model {
  tazuna.model(resource_limit: 50_000_000, budgets: [], scopes: [
    tazuna.scope(
      service: counter(),
      tables: [],
      others_at_most: 1,
      steps: 5,
      explore_depth: 0,
      explore_states: 1,
      waits: [],
      values: [],
    ),
    tazuna.scope(
      service: marks(),
      tables: [],
      others_at_most: 2,
      steps: 3,
      explore_depth: 0,
      explore_states: 1,
      waits: [],
      values: [],
    ),
    tazuna.scope(
      service: calendar_checks(),
      tables: [],
      others_at_most: 1,
      steps: 1,
      explore_depth: 0,
      explore_states: 1,
      waits: [],
      values: [],
    ),
  ])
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

fn add() -> tazuna.Command(Records, Event, Caller, Int, tazuna.Never) {
  tazuna.command(
    name: "add",
    callers: [tazuna.Outside(User)],
    accepts: fn(n: Int) { [#("positive", n > 0)] },
    decide: fn(ctx: CommandContext(Records, Caller, Int)) {
      Ok([Added(ctx.input)])
    },
    ensures: fn(ctx: CommandContext(Records, Caller, Int), records: Records) {
      [#("grows", records.total > ctx.records.total)]
    },
  )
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

fn go() -> tazuna.Command(MarkRecords, MarkEvent, Caller, Nil, tazuna.Never) {
  tazuna.command(
    name: "go",
    callers: [tazuna.Outside(User)],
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

fn mark() -> tazuna.Command(MarkRecords, MarkEvent, Caller, Nil, tazuna.Never) {
  tazuna.command(
    name: "mark",
    callers: [tazuna.Outside(User), tazuna.Own],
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
    init: Records(total: 0),
    apply: apply,
    subscribes: [],
    declares: [tazuna.declare_command(check())],
    machines: [],
    reactions: [],
    invariants: fn(_records: Records) { [] },
    responses: [],
    cascade: 1,
    scenarios: [],
  )
}

/// tazuna/calendar on known dates, and on every date.
fn check() -> tazuna.Command(Records, Event, Caller, Date, tazuna.Never) {
  tazuna.command(
    name: "check",
    callers: [tazuna.Outside(User)],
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

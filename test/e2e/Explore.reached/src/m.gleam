import gleam/option.{type Option, None, Some}
import tazuna.{type CommandContext}
import tazuna/date.{type Date}
import tazuna/duration
import tazuna/instant.{type Instant}

pub type Records {
  Records(total: Int, until: Option(Instant))
}

pub type Event {
  Added(amount: Int)
}

pub type Caller {
  User
}

pub type Booking {
  Booking(by: tazuna.Id, day: Date, at: Instant)
}

pub type Refusal {
  NotAdmin
  Late
  Closed
}

fn apply(ctx: tazuna.ApplyContext(Records), e: Event) -> Records {
  case e {
    Added(n) ->
      Records(
        total: ctx.records.total + n,
        until: Some(instant.add(ctx.now, open_for())),
      )
  }
}

fn open_for() -> duration.Duration {
  duration.add(half_open(), half_open())
}

fn half_open() -> duration.Duration {
  duration.milliseconds(half_open_milliseconds())
}

fn half_open_milliseconds() -> Int {
  5
}

fn add() -> tazuna.Command(Records, Event, Caller, Int, tazuna.Never) {
  tazuna.command(
    name: "add",
    callers: [tazuna.Outside(User)],
    accepts: fn(n: Int) { [#("positive", n > 0)] },
    decide: fn(c: CommandContext(Records, Caller, Int)) { Ok([Added(c.input)]) },
    ensures: fn(c: CommandContext(Records, Caller, Int), r: Records) {
      [#("grows", r.total > c.records.total)]
    },
  )
}

fn schedule() -> tazuna.Command(Records, Event, Caller, Booking, Refusal) {
  tazuna.command(
    name: "schedule",
    callers: [tazuna.Outside(User)],
    accepts: fn(b: Booking) { [#("after the epoch", days(b.day) > 0)] },
    decide: decide_schedule,
    ensures: fn(_c: CommandContext(Records, Caller, Booking), _r: Records) {
      []
    },
  )
}

fn decide_schedule(
  c: CommandContext(Records, Caller, Booking),
) -> Result(List(Event), Refusal) {
  case c.input.by == tazuna.outside_id("admin"), c.records.until {
    False, _ -> Error(NotAdmin)
    True, Some(until) ->
      case instant.is_after(c.input.at, until) {
        True -> Error(Late)
        False -> Ok([Added(days(c.input.day))])
      }
    True, None -> Ok([Added(days(c.input.day))])
  }
}

fn days(d: Date) -> Int {
  date.days_between(from: date.from_epoch_day(0), to: d)
}

fn counter() -> tazuna.Service(Records) {
  tazuna.service(
    name: "counter",
    init: Records(total: 0, until: None),
    apply: apply,
    subscribes: [],
    declares: [
      tazuna.declare_command(add()),
      tazuna.declare_command(schedule()),
    ],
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

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.erase_service(counter())], externals: [])
}

pub fn model() -> tazuna.Model {
  tazuna.model(resource_limit: 50_000_000, budgets: [], scopes: [
    tazuna.scope(
      service: counter(),
      creates: [],
      others_at_most: 1,
      steps: 3,
      explore_depth: 3,
      explore_states: 100,
      waits: [duration.milliseconds(5)],
      values: [
        tazuna.values(of: tazuna.declare_command(add()), try: [tazuna.ints([1])]),
        tazuna.values(of: tazuna.declare_command(schedule()), try: [
          tazuna.dates([date.from_epoch_day(2)]),
          tazuna.outside_ids(1),
        ]),
      ],
    ),
  ])
}

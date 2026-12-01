import gleam/option.{None}
import tazuna.{type CommandContext}
import tazuna/date.{type Date}
import tazuna/duration
import tazuna/instant.{type Instant}

pub type Records {
  Records(total: Int)
}

pub type Event {
  Added(amount: Int)
}

pub type Caller {
  User
}

pub type Booking {
  Booking(by: tazuna.Id, day: Date, from: Instant, until: Instant)
}

fn apply(ctx: tazuna.ApplyContext(Records), e: Event) -> Records {
  case e {
    Added(n) -> Records(total: ctx.records.total + n)
  }
}

fn add() -> tazuna.Command(Records, Event, Caller, Int, tazuna.Never) {
  tazuna.command(
    name: "add",
    callers: [tazuna.Outside(User)],
    accepts: fn(n: Int) { [#("positive", n > 0)] },
    decide: fn(c: CommandContext(Records, Int, Caller)) { Ok([Added(c.input)]) },
    ensures: fn(c: CommandContext(Records, Int, Caller), r: Records) {
      [#("grows", r.total > c.records.total)]
    },
  )
}

fn schedule() -> tazuna.Command(Records, Event, Caller, Booking, tazuna.Never) {
  tazuna.command(
    name: "schedule",
    callers: [tazuna.Outside(User)],
    accepts: fn(b: Booking) { [#("after the epoch", days(b.day) > 0)] },
    decide: fn(c: CommandContext(Records, Booking, Caller)) {
      case instant.is_before(c.input.from, c.input.until) {
        True -> Ok([Added(days(c.input.day))])
        False -> Ok([])
      }
    },
    ensures: fn(_c: CommandContext(Records, Booking, Caller), _r: Records) {
      []
    },
  )
}

fn days(d: Date) -> Int {
  date.days_between(from: date.from_epoch_day(0), to: d)
}

fn counter() -> tazuna.Service(Records) {
  tazuna.service(
    name: "counter",
    init: Records(total: 0),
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
      ],
    ),
  ])
}

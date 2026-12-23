import gleam/option
import tazuna
import tazuna/date
import tazuna/duration
import tazuna/instant

pub type Data {
  Data(total: Int)
}

pub type Event {
  Added(amount: Int)
}

pub type Caller {
  User
}

pub type Booking {
  Booking(
    by: tazuna.Id,
    day: date.Date,
    from: instant.Instant,
    until: instant.Instant,
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [])
}

pub fn model() -> tazuna.Model {
  tazuna.model(
    resource_limit: 50_000_000,
    try_limit: 100_000,
    budgets: tazuna.budgets(
      questions: option.None,
      states: option.None,
      steps_run: option.None,
    ),
    scopes: [
      tazuna.scope(
        service: counter(),
        bounds: tazuna.bounds(max_items: 1, except: []),
        explore: tazuna.explore(
          max_depth: 3,
          max_states: 100,
          advances: [duration.milliseconds(5)],
          values: tazuna.values(
            ints: [1],
            strings: [],
            dates: [date.from_epoch_day(1)],
            outside_ids: 1,
          ),
          except: [],
        ),
        search: tazuna.search(max_steps: 3),
      ),
    ],
  )
}

fn counter() -> tazuna.Service(Data) {
  tazuna.service(
    name: "counter",
    initial: Data(total: 0),
    apply: apply,
    declarations: [
      tazuna.declare_command(add()),
      tazuna.declare_command(schedule()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: invariants(),
    deadlines: [acknowledged()],
    cascade_limit: 1,
  )
}

fn apply(ctx: tazuna.ApplyContext(Data), event: Event) -> Data {
  case event {
    Added(n) -> Data(total: ctx.data.total + n)
  }
}

fn add() -> tazuna.Command(Data, Event, Caller, Int, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [tazuna.rule("positive", fn(n: Int) { n > 0 })],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, Int)) {
      Ok([Added(ctx.payload)])
    },
    ensures: [
      tazuna.rule("grows", fn(after: tazuna.After(Data, Caller, Int)) {
        after.data.total > after.ctx.data.total
      }),
    ],
  )
}

fn schedule() -> tazuna.Command(Data, Event, Caller, Booking, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [
      tazuna.rule("after_the_epoch", fn(b: Booking) { days(b.day) > 0 }),
    ],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, Booking)) {
      case instant.is_before(ctx.payload.from, ctx.payload.until) {
        True -> Ok([Added(days(ctx.payload.day))])
        False -> Ok([])
      }
    },
    ensures: [],
  )
}

fn days(d: date.Date) -> Int {
  date.days_between(from: date.from_epoch_day(0), to: d)
}

fn invariants() -> List(tazuna.Rule(Data)) {
  [tazuna.rule("below_three", fn(data: Data) { data.total < 3 })]
}

fn acknowledged() -> tazuna.Deadline(Data, Event) {
  tazuna.deadline(
    after: fn(_event: Event) { True },
    then: fn(_t: Event, _event: Event) { False },
    within: duration.milliseconds(1),
    at: fn(_data: Data, _event: Event) { option.None },
  )
}

// A second model, whose helper `pause` must add nothing to what a run of `model` tries.
pub fn patient() -> tazuna.Model {
  tazuna.model(
    resource_limit: 50_000_000,
    try_limit: 100_000,
    budgets: tazuna.budgets(
      questions: option.None,
      states: option.None,
      steps_run: option.None,
    ),
    scopes: [
      tazuna.scope(
        service: counter(),
        bounds: tazuna.bounds(max_items: 1, except: []),
        explore: tazuna.explore(
          max_depth: 3,
          max_states: 100,
          advances: [pause()],
          values: tazuna.values(
            ints: [1],
            strings: [],
            dates: [date.from_epoch_day(1)],
            outside_ids: 1,
          ),
          except: [],
        ),
        search: tazuna.search(max_steps: 3),
      ),
    ],
  )
}

fn pause() -> duration.Duration {
  duration.milliseconds(3)
}

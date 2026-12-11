import gleam/option
import tazuna
import tazuna/date
import tazuna/duration
import tazuna/instant

pub type Data {
  Data(total: Int, until: option.Option(instant.Instant))
}

pub type Event {
  Added(amount: Int)
}

pub type Caller {
  User
}

pub type Booking {
  Booking(by: tazuna.Id, day: date.Date, at: instant.Instant)
}

pub type Refusal {
  NotAdmin
  Late
  Closed
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [])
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
          max_depth: 3,
          max_states: 100,
          items_at_most: 1,
          advances: [duration.milliseconds(5)],
          values: [
            tazuna.values(
              of: tazuna.command_input(add()),
              ints: [1],
              strings: [],
              dates: [],
              outside_ids: 0,
            ),
            tazuna.values(
              of: tazuna.command_input(schedule()),
              ints: [],
              strings: [],
              dates: [date.from_epoch_day(2)],
              outside_ids: 1,
            ),
          ],
        ),
        search: tazuna.search(max_steps: 3),
      ),
    ],
  )
}

fn counter() -> tazuna.Service(Data) {
  tazuna.service(
    name: "counter",
    initial: Data(total: 0, until: option.None),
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
    Added(n) ->
      Data(
        total: ctx.data.total + n,
        until: option.Some(instant.add(ctx.now, open_for())),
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
      tazuna.rule("grows", fn(after: tazuna.After(Data, Caller, Int)) {
        after.data.total > after.ctx.data.total
      }),
    ],
  )
}

fn schedule() -> tazuna.Command(
  Data,
  Event,
  Caller,
  Booking,
  Refusal,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [
      tazuna.rule("after_the_epoch", fn(b: Booking) { days(b.day) > 0 }),
    ],
    decide: decide_schedule,
    ensures: [],
  )
}

fn days(d: date.Date) -> Int {
  date.days_between(from: date.from_epoch_day(0), to: d)
}

fn decide_schedule(
  ctx: tazuna.CommandContext(Data, Caller, Booking),
) -> Result(List(Event), Refusal) {
  case ctx.payload.by == tazuna.outside_id("admin"), ctx.data.until {
    False, _ -> Error(NotAdmin)
    True, option.Some(until) ->
      case instant.is_after(ctx.payload.at, until) {
        True -> Error(Late)
        False -> Ok([Added(days(ctx.payload.day))])
      }
    True, option.None -> Ok([Added(days(ctx.payload.day))])
  }
}

fn invariants() -> List(tazuna.Rule(Data)) {
  [tazuna.rule("below_three", fn(data: Data) { data.total < 3 })]
}

fn acknowledged() -> tazuna.Deadline(Data, Event) {
  tazuna.deadline(
    name: "acknowledged",
    after: fn(_event: Event) { True },
    then: fn(_t: Event, _event: Event) { False },
    within: duration.milliseconds(1),
    at: fn(_data: Data, _event: Event) { option.None },
  )
}

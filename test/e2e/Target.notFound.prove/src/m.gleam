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

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [])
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
          depth: 3,
          states: 100,
          items_at_most: 1,
          waits: [duration.milliseconds(5)],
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
        search: tazuna.search(steps: 3),
      ),
    ],
  )
}

fn counter() -> tazuna.Service(Records) {
  tazuna.service(
    name: "counter",
    initial: Records(total: 0, until: None),
    apply: apply,
    declarations: [
      tazuna.declare_command(add()),
      tazuna.declare_command(schedule()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: invariants(),
    responses: [acknowledged()],
    cascade: 1,
    scenarios: [],
  )
}

fn apply(ctx: tazuna.ApplyContext(Records), event: Event) -> Records {
  case event {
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
    decide: fn(ctx: CommandContext(Records, Caller, Int)) {
      Ok([Added(ctx.input)])
    },
    ensures: [
      tazuna.rule("grows", fn(after: tazuna.After(Records, Caller, Int)) {
        after.records.total > after.ctx.records.total
      }),
    ],
  )
}

fn schedule() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Booking,
  Refusal,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "schedule",
    callers: tazuna.outside(User, []),
    accepts: [
      tazuna.rule("after the epoch", fn(b: Booking) { days(b.day) > 0 }),
    ],
    decide: decide_schedule,
    ensures: [],
  )
}

fn days(d: Date) -> Int {
  date.days_between(from: date.from_epoch_day(0), to: d)
}

fn decide_schedule(
  ctx: CommandContext(Records, Caller, Booking),
) -> Result(List(Event), Refusal) {
  case ctx.input.by == tazuna.outside_id("admin"), ctx.records.until {
    False, _ -> Error(NotAdmin)
    True, Some(until) ->
      case instant.is_after(ctx.input.at, until) {
        True -> Error(Late)
        False -> Ok([Added(days(ctx.input.day))])
      }
    True, None -> Ok([Added(days(ctx.input.day))])
  }
}

fn invariants() -> List(tazuna.Rule(Records)) {
  [tazuna.rule("below three", fn(records: Records) { records.total < 3 })]
}

fn acknowledged() -> tazuna.Response(Records, Event) {
  tazuna.response(
    name: "acknowledged",
    after: fn(_event: Event) { True },
    then: fn(_t: Event, _event: Event) { False },
    within: duration.milliseconds(1),
    deadline: fn(_records: Records, _event: Event) { None },
  )
}

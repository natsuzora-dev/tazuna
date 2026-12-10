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
              dates: [date.from_epoch_day(1)],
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
    initial: Records(total: 0),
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
    Added(n) -> Records(total: ctx.records.total + n)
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
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "schedule",
    callers: tazuna.outside(User, []),
    accepts: [
      tazuna.rule("after the epoch", fn(b: Booking) { days(b.day) > 0 }),
    ],
    decide: fn(ctx: CommandContext(Records, Caller, Booking)) {
      case instant.is_before(ctx.input.from, ctx.input.until) {
        True -> Ok([Added(days(ctx.input.day))])
        False -> Ok([])
      }
    },
    ensures: [],
  )
}

fn days(d: Date) -> Int {
  date.days_between(from: date.from_epoch_day(0), to: d)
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

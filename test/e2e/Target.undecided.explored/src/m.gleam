import gleam/option
import tazuna
import tazuna/duration

pub type Data {
  Data(total: Int)
}

pub type Event {
  Added(amount: Int)
  Overshot
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [])
}

pub fn model() -> tazuna.Model {
  limited(50_000_000)
}

/// z3 answers no question within this limit.
pub fn no_answer() -> tazuna.Model {
  limited(1)
}

fn limited(resource_limit: Int) -> tazuna.Model {
  tazuna.model(resource_limit:, try_limit: 100_000, scopes: [
    tazuna.scope(
      service: counter(),
      bounds: tazuna.bounds(max_items: 1, except: []),
      explore: tazuna.explore(
        advances: [duration.milliseconds(5)],
        values: tazuna.values(ints: [1], strings: [], dates: [], outside_ids: 0),
        except: [],
      ),
    ),
  ])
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
    invariants: invariants(),
    deadlines: [acknowledged(), overshoot_undone()],
    cascade_limit: 1,
  )
}

fn apply(ctx: tazuna.ApplyContext(Data), event: Event) -> Data {
  case event {
    Added(n) -> Data(total: ctx.data.total + 2 * n)
    Overshot -> ctx.data
  }
}

fn add() -> tazuna.Command(Data, Event, Caller, Int, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [tazuna.rule("positive", fn(n: Int) { n > 0 })],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, Int)) {
      Ok(case ctx.data.total == 9 {
        True -> [Added(ctx.payload), Overshot]
        False -> [Added(ctx.payload)]
      })
    },
    ensures: [
      tazuna.rule("grows", fn(after: tazuna.After(Data, Caller, Int)) {
        after.data.total > after.ctx.data.total
      }),
    ],
  )
}

fn invariants() -> List(tazuna.Rule(Data)) {
  [tazuna.rule("not_seven", fn(data: Data) { data.total != 7 })]
}

fn acknowledged() -> tazuna.Deadline(Data, Event) {
  tazuna.deadline(
    after: fn(_event: Event) { True },
    then: fn(_t: Event, _event: Event) { False },
    within: duration.milliseconds(1),
    at: fn(_data: Data, _event: Event) { option.None },
  )
}

/// No total is odd, so no run opens it.
fn overshoot_undone() -> tazuna.Deadline(Data, Event) {
  tazuna.deadline(
    after: fn(event: Event) { event == Overshot },
    then: fn(_t: Event, _event: Event) { False },
    within: duration.milliseconds(1),
    at: fn(_data: Data, _event: Event) { option.None },
  )
}

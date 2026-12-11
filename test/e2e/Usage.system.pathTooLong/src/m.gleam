import gleam/option
import tazuna
import tazuna/duration

pub type Data {
  Data(total: Int)
}

pub type Event {
  Added(amount: Int)
}

pub type Caller {
  User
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
    initial: Data(total: 0),
    apply: apply,
    declarations: [
      tazuna.declare_command(add()),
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
        "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
        fn(after: tazuna.After(Data, Caller, Int)) {
          after.data.total > after.ctx.data.total
        },
      ),
    ],
  )
}

fn invariants() -> List(tazuna.Rule(Data)) {
  [tazuna.rule("below three", fn(data: Data) { data.total < 3 })]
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

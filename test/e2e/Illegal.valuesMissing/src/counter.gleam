//// The README's counter without its rule that the amount is positive. The amount then has no boundaries and the
//// scope gives it no values, so explore would try no `add`, and check refuses the model.

import gleam/option
import tazuna

pub type Data {
  Data(count: Int)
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
          advances: [],
          values: tazuna.values(
            ints: [],
            strings: [],
            dates: [],
            outside_ids: 0,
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
    initial: Data(count: 0),
    apply: fn(ctx: tazuna.ApplyContext(Data), event) {
      case event {
        Added(amount) -> Data(count: ctx.data.count + amount)
      }
    },
    declarations: [tazuna.declare_command(add())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [
      tazuna.rule("the_count_is_never_negative", fn(data: Data) {
        data.count >= 0
      }),
    ],
    deadlines: [],
    cascade_limit: 1,
  )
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
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, Int)) {
      Ok([Added(ctx.payload)])
    },
    ensures: [],
  )
}

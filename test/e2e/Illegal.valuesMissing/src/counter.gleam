//// The README's counter without its rule that the amount is positive. The amount then has no boundaries and the
//// scope gives it no values, so explore would try no `add`, and check refuses the model.

import tazuna.{type CommandContext}

pub type Records {
  Records(count: Int)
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
          waits: [],
          values: [],
        ),
        search: tazuna.search(steps: 3),
      ),
    ],
  )
}

fn counter() -> tazuna.Service(Records) {
  tazuna.service(
    name: "counter",
    initial: Records(count: 0),
    apply: fn(ctx: tazuna.ApplyContext(Records), event) {
      case event {
        Added(amount) -> Records(count: ctx.records.count + amount)
      }
    },
    declarations: [tazuna.declare_command(add())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [
      tazuna.rule("the count is never negative", fn(records: Records) {
        records.count >= 0
      }),
    ],
    deadlines: [],
    cascade: 1,
    scenarios: [],
  )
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
    accepts: [],
    decide: fn(ctx: CommandContext(Records, Caller, Int)) {
      Ok([Added(ctx.input)])
    },
    ensures: [],
  )
}

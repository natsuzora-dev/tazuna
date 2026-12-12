import gleam/option
import tazuna

pub type Data {
  Data(log: List(String))
}

pub type Other {
  Other(items: List(Int))
}

pub type Event {
  Added(title: String)
}

pub type Caller {
  User
}

fn tasks() -> tazuna.Service(Data) {
  tazuna.service(
    name: "tasks",
    initial: Data(log: []),
    apply: fn(ctx: tazuna.ApplyContext(Data), _e: Event) { ctx.data },
    declarations: [],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade_limit: 10,
  )
}

/// A service the spec does not hold, with the name of one it does and another data type.
fn namesake() -> tazuna.Service(Other) {
  tazuna.service(
    name: "tasks",
    initial: Other(items: []),
    apply: fn(ctx: tazuna.ApplyContext(Other), _e: Event) { ctx.data },
    declarations: [],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade_limit: 10,
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(tasks())], externals: [])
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
        service: namesake(),
        bounds: tazuna.bounds(max_items: 3, except: [
          tazuna.bound(of: fn(d: Other) { d.items }, max_items: 2),
        ]),
        explore: tazuna.explore(
          max_depth: 0,
          max_states: 1,
          advances: [],
          values: tazuna.values(
            ints: [],
            strings: ["a"],
            dates: [],
            outside_ids: 0,
          ),
          except: [],
        ),
        search: tazuna.search(max_steps: 5),
      ),
    ],
  )
}

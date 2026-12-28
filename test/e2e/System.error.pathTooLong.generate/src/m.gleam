import gleam/option
import tazuna

pub type Data {
  Data
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [tazuna.any_service(short()), tazuna.any_service(long())],
    externals: [],
  )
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
        service: short(),
        bounds: tazuna.bounds(max_items: 0, except: []),
        explore: tazuna.explore(
          max_depth: 1,
          max_states: 1,
          advances: [],
          values: tazuna.values(
            ints: [],
            strings: [],
            dates: [],
            outside_ids: 0,
          ),
          except: [],
        ),
        search: tazuna.search(max_steps: 1),
      ),
      tazuna.scope(
        service: long(),
        bounds: tazuna.bounds(max_items: 0, except: []),
        explore: tazuna.explore(
          max_depth: 1,
          max_states: 1,
          advances: [],
          values: tazuna.values(
            ints: [],
            strings: [],
            dates: [],
            outside_ids: 0,
          ),
          except: [],
        ),
        search: tazuna.search(max_steps: 1),
      ),
    ],
  )
}

fn short() -> tazuna.Service(Data) {
  tazuna.service(
    name: "alpha",
    initial: Data,
    apply: fn(_ctx, _event: tazuna.Never) { Data },
    declarations: [],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade_limit: 0,
  )
}

/// A directory of this name is one byte longer than any platform takes.
fn long() -> tazuna.Service(Data) {
  tazuna.service(
    name: "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz",
    initial: Data,
    apply: fn(_ctx, _event: tazuna.Never) { Data },
    declarations: [],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade_limit: 0,
  )
}

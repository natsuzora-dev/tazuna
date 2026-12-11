//// `see` puts a number in the bag `seen`, which the model bounds apart from the other collections with a `bound`:
//// the line names that bound under `except`.

import gleam/option
import tazuna
import tazuna/bag

pub type Data {
  Data(seen: bag.Bag(Int), tags: bag.Bag(Int))
}

pub type Event {
  Saw(n: Int)
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(seen())], externals: [])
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
        service: seen(),
        bounds: tazuna.bounds(max_items: 1, except: [
          tazuna.bound(of: fn(data: Data) { data.seen }, max_items: 2),
        ]),
        explore: tazuna.explore(
          max_depth: 0,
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

fn seen() -> tazuna.Service(Data) {
  tazuna.service(
    name: "seen",
    initial: Data(seen: bag.from_list([]), tags: bag.from_list([])),
    apply: apply,
    declarations: [tazuna.declare_command(see())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [
      tazuna.rule("positive", fn(data: Data) {
        bag.all(data.seen, satisfying: fn(n) { n > 0 })
      }),
    ],
    deadlines: [],
    cascade_limit: 1,
  )
}

fn apply(ctx: tazuna.ApplyContext(Data), event: Event) -> Data {
  case event {
    Saw(n) -> Data(..ctx.data, seen: bag.insert(ctx.data.seen, n))
  }
}

fn see() -> tazuna.Command(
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
      Ok([Saw(ctx.payload)])
    },
    ensures: [],
  )
}

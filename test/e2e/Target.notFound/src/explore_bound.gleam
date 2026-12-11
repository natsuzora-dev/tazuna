//// A third tag needs two tags held, past the bounds' `at_most` 1, so `Crowded` is unreachable within the bounds.
//// explore checks the step that adds the second tag but keeps no state past the bound, so it does not reach
//// `Crowded` either.

import tazuna
import tazuna/bag

pub type Data {
  Data(tags: bag.Bag(String))
}

pub type Event {
  Tagged(name: String)
  Crowded
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(tags())], externals: [])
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
        service: tags(),
        bounds: tazuna.bounds(max_items: 1, except: []),
        explore: tazuna.explore(
          max_depth: 3,
          max_states: 100,
          items_at_most: 1,
          advances: [],
          values: [
            tazuna.values(
              of: tazuna.command_input(tag()),
              ints: [],
              strings: ["a"],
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

fn tags() -> tazuna.Service(Data) {
  tazuna.service(
    name: "tags",
    initial: Data(tags: bag.from_list([])),
    apply: apply,
    declarations: [tazuna.declare_command(tag())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade_limit: 1,
  )
}

fn apply(ctx: tazuna.ApplyContext(Data), event: Event) -> Data {
  let data = ctx.data
  case event {
    Tagged(t) -> Data(tags: bag.insert(data.tags, t))
    Crowded -> data
  }
}

fn tag() -> tazuna.Command(
  Data,
  Event,
  Caller,
  String,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, String)) {
      case bag.size(ctx.data.tags) >= 2 {
        True -> Ok([Crowded])
        False -> Ok([Tagged(ctx.payload)])
      }
    },
    ensures: [],
  )
}

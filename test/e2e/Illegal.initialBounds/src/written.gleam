//// The initial data hold two tags, past the bounds' `at_most` 1, though the bound of 3 on `others` gives the bag
//// type slots for them. No state prove and explore speak of is one a run starts from, so check refuses the model.

import gleam/option
import tazuna
import tazuna/bag

pub type Data {
  Data(tags: bag.Bag(String), others: bag.Bag(String))
}

pub type Event {
  Tagged(name: String)
  Crowded
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(seeded())], externals: [])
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
        service: seeded(),
        bounds: tazuna.bounds(max_items: 1, except: [
          tazuna.bound(
            of: tazuna.bag_field(fn(data: Data) { data.others }),
            max_items: 3,
          ),
        ]),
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

fn seeded() -> tazuna.Service(Data) {
  tazuna.service(
    name: "seeded",
    initial: Data(tags: bag.from_list(["x", "y"]), others: bag.from_list([])),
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
    Tagged(t) -> Data(..data, tags: bag.insert(data.tags, t))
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

import tazuna
import tazuna/bag

/// A captured bag of five gives `Bag(Int)` five slots; the data' bag is still checked within its bound of 1.
pub type Data {
  Data(seen: bag.Bag(Int))
}

pub type Event {
  Dropped(value: Int)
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
      questions: tazuna.no_limit(),
      states: tazuna.no_limit(),
      transitions: tazuna.no_limit(),
    ),
    scopes: [
      tazuna.scope(
        service: seen(),
        bounds: tazuna.bounds(max_items: 1, except: []),
        explore: tazuna.explore(
          max_depth: 0,
          max_states: 1,
          items_at_most: 1,
          advances: [],
          values: [
            tazuna.values(
              of: tazuna.command_input(drop()),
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

fn seen() -> tazuna.Service(Data) {
  let allowed = bag.from_list([0, 1, 2, 3, 4])
  tazuna.service(
    name: "seen",
    initial: Data(seen: bag.from_list([])),
    apply: apply,
    declarations: [tazuna.declare_command(drop())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [
      tazuna.rule("never_three", fn(data: Data) {
        bag.size(data.seen) != 3 && bag.size(allowed) == 5
      }),
    ],
    deadlines: [],
    cascade_limit: 1,
  )
}

fn apply(ctx: tazuna.ApplyContext(Data), event: Event) -> Data {
  case event {
    Dropped(n) ->
      Data(seen: bag.filter(ctx.data.seen, keeping: fn(x) { x != n }))
  }
}

fn drop() -> tazuna.Command(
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
      Ok([Dropped(ctx.payload)])
    },
    ensures: [],
  )
}

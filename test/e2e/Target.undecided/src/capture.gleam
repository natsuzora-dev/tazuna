import gleam/option
import tazuna
import tazuna/bag

pub type Data {
  Data(count: Int)
}

pub type Event {
  Seen(value: Int)
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(lister())], externals: [])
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
        service: lister(),
        bounds: tazuna.bounds(max_items: 1, except: []),
        explore: tazuna.explore(
          max_depth: 0,
          max_states: 1,
          items_at_most: 1,
          advances: [],
          values: [
            tazuna.values(
              of: tazuna.command_input(see()),
              ints: [1],
              strings: [],
              dates: [],
              outside_ids: 0,
            ),
          ],
        ),
        search: tazuna.search(max_steps: 5),
      ),
    ],
  )
}

fn lister() -> tazuna.Service(Data) {
  let allowed = bag.from_list([0, 1, 2, 3, 4])
  tazuna.service(
    name: "lister",
    initial: Data(count: 0),
    apply: apply,
    declarations: [tazuna.declare_command(see())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [
      tazuna.rule("listed", fn(data: Data) {
        bag.contains(allowed, data.count) || data.count >= 5
      }),
    ],
    deadlines: [],
    cascade_limit: 1,
  )
}

fn apply(ctx: tazuna.ApplyContext(Data), event: Event) -> Data {
  case event {
    Seen(n) -> Data(count: ctx.data.count + n)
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
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, Int)) {
      Ok([Seen(ctx.payload)])
    },
    ensures: [],
  )
}

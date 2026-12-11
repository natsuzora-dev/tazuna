import gleam/option
import tazuna

pub type Data {
  Data(last: option.Option(tazuna.Id), bad: Bool)
}

pub type Event {
  Made(id: tazuna.Id)
  Bad
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(pool())], externals: [])
}

fn pool() -> tazuna.Service(Data) {
  tazuna.service(
    name: "pool",
    initial: Data(last: option.None, bad: False),
    apply: apply,
    declarations: [
      tazuna.declare_command(make()),
      tazuna.declare_command(mark()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [
      tazuna.rule("not bad", fn(data: Data) { !data.bad }),
    ],
    deadlines: [],
    cascade_limit: 1,
  )
}

fn apply(ctx: tazuna.ApplyContext(Data), event: Event) -> Data {
  case event {
    Made(id) -> Data(..ctx.data, last: option.Some(id))
    Bad -> Data(..ctx.data, bad: True)
  }
}

fn make() -> tazuna.Command(
  Data,
  Event,
  Caller,
  Nil,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, Nil)) {
      Ok([
        Made(tazuna.fresh(ctx.fresh, "a")),
        Made(tazuna.fresh(ctx.fresh, "b")),
      ])
    },
    ensures: [],
  )
}

fn mark() -> tazuna.Command(
  Data,
  Event,
  Caller,
  tazuna.Id,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, tazuna.Id)) {
      case ctx.data.last == option.Some(ctx.payload) {
        True -> Ok([Bad])
        False -> Ok([])
      }
    },
    ensures: [],
  )
}

pub fn model() -> tazuna.Model {
  tazuna.model(
    resource_limit: 50_000_000,
    try_limit: 100,
    budgets: tazuna.budgets(
      questions: tazuna.no_limit(),
      states: tazuna.no_limit(),
      transitions: tazuna.no_limit(),
    ),
    scopes: [
      tazuna.scope(
        service: pool(),
        bounds: tazuna.bounds(max_items: 3, except: []),
        explore: tazuna.explore(
          max_depth: 3,
          max_states: 1000,
          items_at_most: 1,
          advances: [],
          values: [
            tazuna.values(
              of: tazuna.command_input(mark()),
              ints: [],
              strings: [],
              dates: [],
              outside_ids: 1,
            ),
          ],
        ),
        search: tazuna.search(max_steps: 3),
      ),
    ],
  )
}

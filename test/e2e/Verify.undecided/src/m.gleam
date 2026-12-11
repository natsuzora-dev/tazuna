import gleam/option
import tazuna

pub type Data {
  Data(made: Int)
}

pub type Event {
  Made(id: tazuna.Id)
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
    initial: Data(made: 0),
    apply: apply,
    declarations: [
      tazuna.declare_command(make()),
      tazuna.declare_query(peek()),
      tazuna.declare_query(made()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade_limit: 1,
  )
}

fn apply(ctx: tazuna.ApplyContext(Data), event: Event) -> Data {
  case event {
    Made(_) -> Data(made: ctx.data.made + 1)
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
        Made(tazuna.fresh(ctx.fresh, "c")),
        Made(tazuna.fresh(ctx.fresh, "d")),
        Made(tazuna.fresh(ctx.fresh, "e")),
        Made(tazuna.fresh(ctx.fresh, "f")),
        Made(tazuna.fresh(ctx.fresh, "g")),
        Made(tazuna.fresh(ctx.fresh, "h")),
        Made(tazuna.fresh(ctx.fresh, "i")),
        Made(tazuna.fresh(ctx.fresh, "j")),
      ])
    },
    ensures: [],
  )
}

fn peek() -> tazuna.Query(Data, Caller, tazuna.Id, Nil, tazuna.OutsideOnly) {
  tazuna.query(
    callers: tazuna.outside(User, []),
    validates: [],
    resolve: fn(_ctx: tazuna.QueryContext(Data, Caller, tazuna.Id)) { Nil },
  )
}

fn made() -> tazuna.Query(Data, Caller, Nil, Int, tazuna.OutsideOnly) {
  tazuna.query(
    callers: tazuna.outside(User, []),
    validates: [],
    resolve: fn(ctx: tazuna.QueryContext(Data, Caller, Nil)) { ctx.data.made },
  )
}

pub fn model() -> tazuna.Model {
  tazuna.model(
    resource_limit: 50_000_000,
    try_limit: 100,
    budgets: tazuna.budgets(
      questions: option.None,
      states: option.None,
      steps_run: option.None,
    ),
    scopes: [
      tazuna.scope(
        service: pool(),
        bounds: tazuna.bounds(max_items: 1, except: []),
        explore: tazuna.explore(
          max_depth: 0,
          max_states: 1,
          items_at_most: 1,
          advances: [],
          values: [
            tazuna.values(
              of: tazuna.query_input(peek()),
              ints: [],
              strings: [],
              dates: [],
              outside_ids: 1,
            ),
          ],
        ),
        search: tazuna.search(max_steps: 1),
      ),
    ],
  )
}

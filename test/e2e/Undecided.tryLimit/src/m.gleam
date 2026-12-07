import tazuna.{type CommandContext, type Id, type QueryContext}

pub type Records {
  Records(made: Int)
}

pub type Event {
  Made(id: Id)
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(pool())], externals: [])
}

fn pool() -> tazuna.Service(Records) {
  tazuna.service(
    name: "pool",
    initial: Records(made: 0),
    apply: apply,
    declarations: [
      tazuna.declare_command(make()),
      tazuna.declare_query(peek()),
      tazuna.declare_query(made()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: fn(_records) { [] },
    responses: [],
    cascade: 1,
    scenarios: [],
  )
}

fn apply(ctx: tazuna.ApplyContext(Records), event: Event) -> Records {
  case event {
    Made(_) -> Records(made: ctx.records.made + 1)
  }
}

fn make() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Nil,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "make",
    callers: tazuna.outside(User, []),
    accepts: fn(_input) { [] },
    decide: fn(ctx: CommandContext(Records, Caller, Nil)) {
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
    ensures: fn(_ctx, _records) { [] },
  )
}

fn peek() -> tazuna.Query(Records, Caller, Id, Nil, tazuna.OutsideOnly) {
  tazuna.query(
    name: "peek",
    callers: tazuna.outside(User, []),
    accepts: fn(_id) { [] },
    resolve: fn(_ctx: QueryContext(Records, Caller, Id)) { Nil },
  )
}

fn made() -> tazuna.Query(Records, Caller, Nil, Int, tazuna.OutsideOnly) {
  tazuna.query(
    name: "made",
    callers: tazuna.outside(User, []),
    accepts: fn(_input) { [] },
    resolve: fn(ctx: QueryContext(Records, Caller, Nil)) { ctx.records.made },
  )
}

pub fn model() -> tazuna.Model {
  tazuna.model(
    resource_limit: 50_000_000,
    budgets: [tazuna.tries(at_most: 100)],
    scopes: [
      tazuna.scope(
        service: pool(),
        bounds: tazuna.bounds(at_most: 1, except: []),
        explore: tazuna.explore(
          depth: 0,
          states: 1,
          items_at_most: 1,
          waits: [],
          values: [],
        ),
        search: tazuna.search(steps: 1),
      ),
    ],
  )
}

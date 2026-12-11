import tazuna
import tazuna/table

pub type Data {
  Data(used: table.Table(tazuna.Id, Bool))
}

pub type Event {
  Made(id: tazuna.Id)
  Used(id: tazuna.Id)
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
    initial: Data(used: table.new()),
    apply: apply,
    declarations: [
      tazuna.declare_command(make()),
      tazuna.declare_command(mark()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [
      tazuna.rule("fewer_than_6_used", fn(data: Data) {
        table.count(data.used, where: fn(_id, used) { used }) < 6
      }),
    ],
    deadlines: [],
    cascade_limit: 1,
  )
}

fn apply(ctx: tazuna.ApplyContext(Data), event: Event) -> Data {
  case event {
    Made(id) -> Data(used: table.insert(ctx.data.used, id, False))
    Used(id) -> Data(used: table.insert(ctx.data.used, id, True))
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
      case table.get(ctx.data.used, ctx.payload) {
        Ok(False) -> Ok([Used(ctx.payload)])
        _ -> Ok([])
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
        bounds: tazuna.bounds(max_items: 10, except: []),
        explore: tazuna.explore(
          max_depth: 7,
          max_states: 100_000,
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
        search: tazuna.search(max_steps: 7),
      ),
    ],
  )
}

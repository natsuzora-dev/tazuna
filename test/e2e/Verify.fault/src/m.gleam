import tazuna
import tazuna/table

pub type Records {
  Records(used: table.Table(tazuna.Id, Bool))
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

fn pool() -> tazuna.Service(Records) {
  tazuna.service(
    name: "pool",
    initial: Records(used: table.new()),
    apply: apply,
    declarations: [
      tazuna.declare_command(make()),
      tazuna.declare_command(mark()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [
      tazuna.rule("fewer than 6 used", fn(records: Records) {
        table.count(records.used, where: fn(_id, used) { used }) < 6
      }),
    ],
    deadlines: [],
    cascade: 1,
  )
}

fn apply(ctx: tazuna.ApplyContext(Records), event: Event) -> Records {
  case event {
    Made(id) -> Records(used: table.insert(ctx.records.used, id, False))
    Used(id) -> Records(used: table.insert(ctx.records.used, id, True))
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
    accepts: [],
    decide: fn(ctx: tazuna.CommandContext(Records, Caller, Nil)) {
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
  Records,
  Event,
  Caller,
  tazuna.Id,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "mark",
    callers: tazuna.outside(User, []),
    accepts: [],
    decide: fn(ctx: tazuna.CommandContext(Records, Caller, tazuna.Id)) {
      case table.get(ctx.records.used, ctx.input) {
        Ok(False) -> Ok([Used(ctx.input)])
        _ -> Ok([])
      }
    },
    ensures: [],
  )
}

pub fn model() -> tazuna.Model {
  tazuna.model(
    resource_limit: 50_000_000,
    tries: 100,
    budgets: tazuna.budgets(
      questions: tazuna.no_limit(),
      states: tazuna.no_limit(),
      transitions: tazuna.no_limit(),
    ),
    scopes: [
      tazuna.scope(
        service: pool(),
        bounds: tazuna.bounds(at_most: 10, except: []),
        explore: tazuna.explore(
          depth: 7,
          states: 100_000,
          items_at_most: 1,
          waits: [],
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
        search: tazuna.search(steps: 7),
      ),
    ],
  )
}

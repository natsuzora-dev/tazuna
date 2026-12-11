import gleam/option
import tazuna

pub type Records {
  Records(last: option.Option(tazuna.Id), bad: Bool)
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

fn pool() -> tazuna.Service(Records) {
  tazuna.service(
    name: "pool",
    initial: Records(last: option.None, bad: False),
    apply: apply,
    declarations: [
      tazuna.declare_command(make()),
      tazuna.declare_command(mark()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [
      tazuna.rule("not bad", fn(records: Records) { !records.bad }),
    ],
    deadlines: [],
    cascade: 1,
  )
}

fn apply(ctx: tazuna.ApplyContext(Records), event: Event) -> Records {
  case event {
    Made(id) -> Records(..ctx.records, last: option.Some(id))
    Bad -> Records(..ctx.records, bad: True)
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
      case ctx.records.last == option.Some(ctx.input) {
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
    tries: 100,
    budgets: tazuna.budgets(
      questions: tazuna.no_limit(),
      states: tazuna.no_limit(),
      transitions: tazuna.no_limit(),
    ),
    scopes: [
      tazuna.scope(
        service: pool(),
        bounds: tazuna.bounds(at_most: 3, except: []),
        explore: tazuna.explore(
          depth: 3,
          states: 1000,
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
        search: tazuna.search(steps: 3),
      ),
    ],
  )
}

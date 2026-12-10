//// The command's decide calls a function that returns a `Limit`: the solver has no value for the structure value its
//// body builds, so check refuses the model at the built-in in that body.

import tazuna.{type CommandContext}
import tazuna/table.{type Table}

pub type Records {
  Records(seen: Table(Int, Int))
}

pub type Event {
  Seen(value: Int)
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(watcher())], externals: [])
}

pub fn model() -> tazuna.Model {
  tazuna.model(
    resource_limit: 50_000_000,
    tries: 100_000,
    budgets: tazuna.budgets(
      questions: tazuna.no_limit(),
      states: tazuna.no_limit(),
      transitions: tazuna.no_limit(),
    ),
    scopes: [
      tazuna.scope(
        service: watcher(),
        bounds: tazuna.bounds(at_most: 1, except: [
          tazuna.bound(
            of: tazuna.table_field(fn(records: Records) { records.seen }),
            at_most: 2,
          ),
        ]),
        explore: tazuna.explore(
          depth: 0,
          states: 1,
          items_at_most: 1,
          waits: [],
          values: [],
        ),
        search: tazuna.search(steps: 5),
      ),
    ],
  )
}

fn watcher() -> tazuna.Service(Records) {
  tazuna.service(
    name: "watcher",
    initial: Records(seen: table.new()),
    apply: apply,
    declarations: [tazuna.declare_command(see())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: invariants(),
    deadlines: [],
    cascade: 1,
    scenarios: [],
  )
}

fn apply(ctx: tazuna.ApplyContext(Records), event: Event) -> Records {
  let records = ctx.records
  case event {
    Seen(n) -> Records(seen: table.insert(records.seen, n, n))
  }
}

fn see() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "see",
    callers: tazuna.outside(User, []),
    accepts: [],
    decide: fn(ctx: CommandContext(Records, Caller, Int)) {
      let limit = no_limit()
      let _ = limit
      Ok([Seen(ctx.input)])
    },
    ensures: [],
  )
}

fn invariants() -> List(tazuna.Rule(Records)) {
  [
    tazuna.rule("in step", fn(records: Records) {
      table.size(records.seen) >= 0
    }),
  ]
}

fn no_limit() -> tazuna.Limit {
  tazuna.no_limit()
}

import tazuna.{type CommandContext}
import tazuna/table.{type Table}

pub type Records {
  Records(tasks: Table(Int, String))
}

pub type Event {
  Added(key: Int)
}

pub type Caller {
  User
}

fn apply(ctx: tazuna.ApplyContext(Records), e: Event) -> Records {
  case e {
    Added(k) -> Records(tasks: table.insert(ctx.records.tasks, k, "task"))
  }
}

fn add() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "add",
    callers: tazuna.outside(User, []),
    accepts: [],
    decide: fn(c: CommandContext(Records, Caller, Int)) { Ok([Added(c.input)]) },
    ensures: [],
  )
}

fn tasks() -> tazuna.Service(Records) {
  tazuna.service(
    name: "tasks",
    initial: Records(tasks: table.new()),
    apply: apply,
    declarations: [tazuna.declare_command(add())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [
      tazuna.rule("at most 2", fn(r: Records) { table.size(r.tasks) <= 2 }),
    ],
    responses: [],
    cascade: 1,
    scenarios: [],
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(tasks())], externals: [])
}

fn scope(slots: Int) -> tazuna.Scope {
  tazuna.scope(
    service: tasks(),
    bounds: tazuna.bounds(at_most: 1, except: [
      tazuna.bound(
        of: tazuna.table_field(fn(r: Records) { r.tasks }),
        at_most: slots,
      ),
    ]),
    explore: tazuna.explore(
      depth: 0,
      states: 1,
      items_at_most: 1,
      waits: [],
      values: [
        tazuna.values(
          of: tazuna.command_input(add()),
          ints: [1],
          strings: [],
          dates: [],
          outside_ids: 0,
        ),
      ],
    ),
    search: tazuna.search(steps: 3),
  )
}

/// Two slots: no step within them breaks the invariant.
pub fn two() -> tazuna.Model {
  tazuna.model(
    resource_limit: 50_000_000,
    tries: 100_000,
    budgets: tazuna.budgets(
      questions: tazuna.no_limit(),
      states: tazuna.no_limit(),
      transitions: tazuna.no_limit(),
    ),
    scopes: [
      scope(2),
    ],
  )
}

/// Three slots and the same resource limit: a step from two tasks breaks it.
pub fn three() -> tazuna.Model {
  tazuna.model(
    resource_limit: 50_000_000,
    tries: 100_000,
    budgets: tazuna.budgets(
      questions: tazuna.no_limit(),
      states: tazuna.no_limit(),
      transitions: tazuna.no_limit(),
    ),
    scopes: [
      scope(3),
    ],
  )
}

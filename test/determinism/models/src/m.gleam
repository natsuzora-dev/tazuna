import tazuna
import tazuna/table

pub type Data {
  Data(tasks: table.Table(Int, String))
}

pub type Event {
  Added(key: Int)
}

pub type Caller {
  User
}

fn apply(ctx: tazuna.ApplyContext(Data), e: Event) -> Data {
  case e {
    Added(k) -> Data(tasks: table.insert(ctx.data.tasks, k, "task"))
  }
}

fn add() -> tazuna.Command(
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
    decide: fn(c: tazuna.CommandContext(Data, Caller, Int)) {
      Ok([Added(c.payload)])
    },
    ensures: [],
  )
}

fn tasks() -> tazuna.Service(Data) {
  tazuna.service(
    name: "tasks",
    initial: Data(tasks: table.new()),
    apply: apply,
    declarations: [tazuna.declare_command(add())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [
      tazuna.rule("at most 2", fn(r: Data) { table.size(r.tasks) <= 2 }),
    ],
    deadlines: [],
    cascade_limit: 1,
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(tasks())], externals: [])
}

fn scope(slots: Int) -> tazuna.Scope {
  tazuna.scope(
    service: tasks(),
    bounds: tazuna.bounds(max_items: 1, except: [
      tazuna.bound(
        of: tazuna.table_field(fn(r: Data) { r.tasks }),
        max_items: slots,
      ),
    ]),
    explore: tazuna.explore(
      max_depth: 0,
      max_states: 1,
      items_at_most: 1,
      advances: [],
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
    search: tazuna.search(max_steps: 3),
  )
}

/// Two slots: no step within them breaks the invariant.
pub fn two() -> tazuna.Model {
  tazuna.model(
    resource_limit: 50_000_000,
    try_limit: 100_000,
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
    try_limit: 100_000,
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

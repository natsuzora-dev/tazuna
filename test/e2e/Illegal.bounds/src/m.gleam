import tazuna.{type CommandContext}
import tazuna/table.{type Table}

pub type Records {
  Records(tasks: Table(Int, String))
}

pub type Event {
  Added(title: String)
}

pub type Caller {
  User
}

fn apply(ctx: tazuna.ApplyContext(Records), _e: Event) -> Records {
  let r = ctx.records
  r
}

fn add() -> tazuna.Command(Records, Event, Caller, String, tazuna.Never) {
  tazuna.command(
    name: "add",
    callers: [tazuna.Outside(User)],
    accepts: fn(_t: String) { [] },
    decide: fn(c: CommandContext(Records, Caller, String)) {
      Ok([Added(c.input)])
    },
    ensures: fn(_c, _r) { [] },
  )
}

fn tasks(name: String) -> tazuna.Service(Records) {
  tazuna.service(
    name: name,
    init: Records(tasks: table.new()),
    apply: apply,
    subscribes: [],
    declares: [tazuna.declare_command(add())],
    machines: [],
    reactions: [],
    invariants: fn(_r) { [] },
    responses: [],
    cascade: 10,
    scenarios: [],
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.erase_service(tasks("tasks"))], externals: [])
}

pub fn model() -> tazuna.Model {
  tazuna.model(resource_limit: 50_000_000, budgets: [], scopes: [
    tazuna.scope(
      service: tasks("tasks"),
      collections_at_most: 3,
      bounds: [
        tazuna.bound(of: tazuna.table_field(task_table), at_most: 2),
        tazuna.bound(
          of: tazuna.table_field(fn(r: Records) { r.tasks }),
          at_most: 1,
        ),
        tazuna.bound(of: tazuna.table_field(first_table), at_most: 1),
      ],
      steps: 5,
      explore: tazuna.explore(depth: 0, states: 1, waits: [], values: []),
    ),
  ])
}

fn task_table(records: Records) -> Table(Int, String) {
  records.tasks
}

/// Not written `fn(r) { r.field }`, so check cannot read which field it names.
fn first_table(records: Records) -> Table(Int, String) {
  case records {
    Records(tasks) -> tasks
  }
}

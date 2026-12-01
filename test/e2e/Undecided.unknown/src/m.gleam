import tazuna.{type CommandContext}
import tazuna/table.{type Table}

pub type Records {
  Records(a: Int, b: Int, c: Int)
}

pub type Event {
  Set(a: Int, b: Int, c: Int)
}

pub type Caller {
  User
}

fn apply(_ctx: tazuna.ApplyContext(Records), e: Event) -> Records {
  case e {
    Set(a, b, c) -> Records(a: a, b: b, c: c)
  }
}

fn set() -> tazuna.Command(Records, Event, Caller, #(Int, Int, Int), Nil) {
  tazuna.command(
    name: "set",
    callers: [tazuna.Outside(User)],
    accepts: fn(x: #(Int, Int, Int)) {
      [#("positive", x.0 > 0 && x.1 > 0 && x.2 > 0)]
    },
    decide: fn(c: CommandContext(Records, #(Int, Int, Int), Caller)) {
      Ok([Set(c.input.0, c.input.1, c.input.2)])
    },
    ensures: fn(_c, _r) { [] },
  )
}

fn cubes() -> tazuna.Service(Records) {
  tazuna.service(
    name: "cubes",
    init: Records(a: 1, b: 1, c: 1),
    apply: apply,
    subscribes: [],
    declares: [tazuna.declare_command(set())],
    machines: [],
    reactions: [],
    invariants: fn(r: Records) {
      [#("no cube sum", r.a * r.a * r.a + r.b * r.b * r.b != r.c * r.c * r.c)]
    },
    responses: [],
    cascade: 1,
    scenarios: [],
  )
}

pub type Tasks {
  Tasks(tasks: Table(Int, String))
}

pub type TaskEvent {
  Added(key: Int, title: String)
}

fn apply_task(ctx: tazuna.ApplyContext(Tasks), e: TaskEvent) -> Tasks {
  case e {
    Added(k, t) -> Tasks(tasks: table.insert(ctx.records.tasks, k, t))
  }
}

fn add() -> tazuna.Command(Tasks, TaskEvent, Caller, Int, tazuna.Never) {
  tazuna.command(
    name: "add",
    callers: [tazuna.Outside(User)],
    accepts: fn(_k: Int) { [] },
    decide: fn(c: CommandContext(Tasks, Int, Caller)) {
      Ok([Added(c.input, "task")])
    },
    ensures: fn(_c, _r) { [] },
  )
}

/// Its invariant needs no solver, but whether a step stays within the slots does, and the solver gives up on that
/// bound question: the verdict is undecided, though the lines about the step say within the bounds.
fn tasks() -> tazuna.Service(Tasks) {
  tazuna.service(
    name: "tasks",
    init: Tasks(tasks: table.new()),
    apply: apply_task,
    subscribes: [],
    declares: [tazuna.declare_command(add())],
    machines: [],
    reactions: [],
    invariants: fn(_r: Tasks) { [#("always", True)] },
    responses: [],
    cascade: 1,
    scenarios: [],
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [tazuna.erase_service(cubes()), tazuna.erase_service(tasks())],
    externals: [],
  )
}

pub fn model() -> tazuna.Model {
  tazuna.model(resource_limit: 1, budgets: [], scopes: [
    tazuna.scope(
      service: cubes(),
      creates: [],
      others_at_most: 1,
      steps: 5,
      explore_depth: 0,
      explore_states: 1,
      waits: [],
      values: [],
    ),
    tazuna.scope(
      service: tasks(),
      creates: [tazuna.create(table: fn(r: Tasks) { r.tasks }, at_most: 2)],
      others_at_most: 1,
      steps: 5,
      explore_depth: 0,
      explore_states: 1,
      waits: [],
      values: [],
    ),
  ])
}

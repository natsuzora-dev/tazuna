import tazuna
import tazuna/table

pub type Data {
  Data(a: Int, b: Int, c: Int)
}

pub type Event {
  Set(a: Int, b: Int, c: Int)
}

pub type Caller {
  User
}

pub type Tasks {
  Tasks(tasks: table.Table(Int, String))
}

pub type TaskEvent {
  Added(key: Int, title: String)
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [tazuna.any_service(cubes()), tazuna.any_service(tasks())],
    externals: [],
  )
}

pub fn model() -> tazuna.Model {
  tazuna.model(
    resource_limit: 1,
    try_limit: 100_000,
    budgets: tazuna.budgets(
      questions: tazuna.no_limit(),
      states: tazuna.no_limit(),
      transitions: tazuna.no_limit(),
    ),
    scopes: [
      tazuna.scope(
        service: cubes(),
        bounds: tazuna.bounds(max_items: 1, except: []),
        explore: tazuna.explore(
          max_depth: 0,
          max_states: 1,
          items_at_most: 1,
          advances: [],
          values: [],
        ),
        search: tazuna.search(max_steps: 5),
      ),
      tazuna.scope(
        service: tasks(),
        bounds: tazuna.bounds(max_items: 1, except: [
          tazuna.bound(
            of: tazuna.table_field(fn(data: Tasks) { data.tasks }),
            max_items: 2,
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
        search: tazuna.search(max_steps: 5),
      ),
    ],
  )
}

fn cubes() -> tazuna.Service(Data) {
  tazuna.service(
    name: "cubes",
    initial: Data(a: 1, b: 1, c: 1),
    apply: apply,
    declarations: [tazuna.declare_command(set())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [
      tazuna.rule("no_cube_sum", fn(data: Data) {
        data.a * data.a * data.a + data.b * data.b * data.b
        != data.c * data.c * data.c
      }),
    ],
    deadlines: [],
    cascade_limit: 1,
  )
}

fn apply(_ctx: tazuna.ApplyContext(Data), event: Event) -> Data {
  case event {
    Set(answer, b, ctx) -> Data(a: answer, b: b, c: ctx)
  }
}

fn set() -> tazuna.Command(
  Data,
  Event,
  Caller,
  #(Int, Int, Int),
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [
      tazuna.rule("positive", fn(x: #(Int, Int, Int)) {
        x.0 > 0 && x.1 > 0 && x.2 > 0
      }),
    ],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, #(Int, Int, Int))) {
      Ok([Set(ctx.payload.0, ctx.payload.1, ctx.payload.2)])
    },
    ensures: [],
  )
}

/// Its invariant needs no solver, but whether a step stays within the slots does, and the solver gives up on that
/// bound question: the verdict is undecided, though the lines about the step say within the bounds.
fn tasks() -> tazuna.Service(Tasks) {
  tazuna.service(
    name: "tasks",
    initial: Tasks(tasks: table.new()),
    apply: apply_task,
    declarations: [tazuna.declare_command(add())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [tazuna.rule("always", fn(_data: Tasks) { True })],
    deadlines: [],
    cascade_limit: 1,
  )
}

fn apply_task(ctx: tazuna.ApplyContext(Tasks), event: TaskEvent) -> Tasks {
  case event {
    Added(k, t) -> Tasks(tasks: table.insert(ctx.data.tasks, k, t))
  }
}

fn add() -> tazuna.Command(
  Tasks,
  TaskEvent,
  Caller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(Tasks, Caller, Int)) {
      Ok([Added(ctx.payload, "task")])
    },
    ensures: [],
  )
}

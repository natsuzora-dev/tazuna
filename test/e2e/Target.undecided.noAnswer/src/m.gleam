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

pub type Tasks {
  Tasks(tasks: Table(Int, String))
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
    tries: 100_000,
    budgets: tazuna.budgets(
      questions: tazuna.no_limit(),
      states: tazuna.no_limit(),
      transitions: tazuna.no_limit(),
    ),
    scopes: [
      tazuna.scope(
        service: cubes(),
        bounds: tazuna.bounds(at_most: 1, except: []),
        explore: tazuna.explore(
          depth: 0,
          states: 1,
          items_at_most: 1,
          waits: [],
          values: [],
        ),
        search: tazuna.search(steps: 5),
      ),
      tazuna.scope(
        service: tasks(),
        bounds: tazuna.bounds(at_most: 1, except: [
          tazuna.bound(
            of: tazuna.table_field(fn(records: Tasks) { records.tasks }),
            at_most: 2,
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
        search: tazuna.search(steps: 5),
      ),
    ],
  )
}

fn cubes() -> tazuna.Service(Records) {
  tazuna.service(
    name: "cubes",
    initial: Records(a: 1, b: 1, c: 1),
    apply: apply,
    declarations: [tazuna.declare_command(set())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [
      tazuna.rule("no cube sum", fn(records: Records) {
        records.a * records.a * records.a + records.b * records.b * records.b
        != records.c * records.c * records.c
      }),
    ],
    deadlines: [],
    cascade: 1,
    scenarios: [],
  )
}

fn apply(_ctx: tazuna.ApplyContext(Records), event: Event) -> Records {
  case event {
    Set(answer, b, ctx) -> Records(a: answer, b: b, c: ctx)
  }
}

fn set() -> tazuna.Command(
  Records,
  Event,
  Caller,
  #(Int, Int, Int),
  Nil,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "set",
    callers: tazuna.outside(User, []),
    accepts: [
      tazuna.rule("positive", fn(x: #(Int, Int, Int)) {
        x.0 > 0 && x.1 > 0 && x.2 > 0
      }),
    ],
    decide: fn(ctx: CommandContext(Records, Caller, #(Int, Int, Int))) {
      Ok([Set(ctx.input.0, ctx.input.1, ctx.input.2)])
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
    invariants: [tazuna.rule("always", fn(_records: Tasks) { True })],
    deadlines: [],
    cascade: 1,
    scenarios: [],
  )
}

fn apply_task(ctx: tazuna.ApplyContext(Tasks), event: TaskEvent) -> Tasks {
  case event {
    Added(k, t) -> Tasks(tasks: table.insert(ctx.records.tasks, k, t))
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
    name: "add",
    callers: tazuna.outside(User, []),
    accepts: [],
    decide: fn(ctx: CommandContext(Tasks, Caller, Int)) {
      Ok([Added(ctx.input, "task")])
    },
    ensures: [],
  )
}

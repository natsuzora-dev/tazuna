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
  Added(a: Int, b: Int, c: Int)
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [tazuna.any_service(cubes()), tazuna.any_service(tasks())],
    externals: [],
  )
}

pub fn model() -> tazuna.Model {
  tazuna.model([
    tazuna.scope(
      service: cubes(),
      bounds: tazuna.bounds(max_items: 1, except: []),
      values: [],
    ),
    tazuna.scope(
      service: tasks(),
      bounds: tazuna.bounds(max_items: 1, except: [
        tazuna.bound(of: fn(data: Tasks) { data.tasks }, max_items: 2),
      ]),
      values: [],
    ),
  ])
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

fn set() -> tazuna.Command(Data, Event, Caller, #(Int, Int, Int), tazuna.Never) {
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

/// Its invariant needs no solver, but whether a step stays within the bounds does, and the solver gives up on that:
/// only positive numbers whose cubes add up to a cube add a task, and there are none. So what the lines of its
/// properties say holds within the bounds alone.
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
    Added(a, b, c) ->
      case a * a * a + b * b * b == c * c * c {
        True -> Tasks(tasks: table.insert(ctx.data.tasks, a, "task"))
        False -> ctx.data
      }
  }
}

fn add() -> tazuna.Command(
  Tasks,
  TaskEvent,
  Caller,
  #(Int, Int, Int),
  tazuna.Never,
) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [
      tazuna.rule("positive", fn(x: #(Int, Int, Int)) {
        x.0 > 0 && x.1 > 0 && x.2 > 0
      }),
    ],
    decide: fn(ctx: tazuna.CommandContext(Tasks, Caller, #(Int, Int, Int))) {
      Ok([Added(ctx.payload.0, ctx.payload.1, ctx.payload.2)])
    },
    ensures: [],
  )
}

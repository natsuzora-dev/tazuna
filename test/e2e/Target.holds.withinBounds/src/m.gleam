import gleam/option
import tazuna
import tazuna/duration
import tazuna/table

pub type Data {
  Data(tasks: table.Table(Int, String))
}

pub type Event {
  Added(key: Int, title: String)
}

pub type Caller {
  User
}

pub type Watch {
  Watching
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(tasks())], externals: [])
}

pub fn model() -> tazuna.Model {
  tazuna.model(
    resource_limit: 50_000_000,
    try_limit: 100_000,
    budgets: tazuna.budgets(
      questions: tazuna.no_limit(),
      states: tazuna.no_limit(),
      transitions: tazuna.no_limit(),
    ),
    scopes: [
      tazuna.scope(
        service: tasks(),
        bounds: tazuna.bounds(max_items: 1, except: [
          tazuna.bound(of: tazuna.table_field(task_table), max_items: 2),
          tazuna.bound(of: tazuna.machine_instances(watch()), max_items: 2),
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

fn tasks() -> tazuna.Service(Data) {
  tazuna.service(
    name: "tasks",
    initial: Data(tasks: table.new()),
    apply: apply,
    declarations: [tazuna.declare_command(add())],
    subscriptions: [],
    machines: [tazuna.any_machine(watch())],
    reactions: [],
    invariants: invariants(),
    deadlines: [every_task_is_titled()],
    cascade_limit: 1,
  )
}

fn apply(ctx: tazuna.ApplyContext(Data), event: Event) -> Data {
  let data = ctx.data
  case event {
    Added(k, t) -> Data(tasks: table.insert(data.tasks, k, t))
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
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, Int)) {
      Ok([Added(ctx.payload, "task")])
    },
    ensures: [],
  )
}

/// Its table of instances has no create, so the bounds name it by the machine.
fn watch() -> tazuna.Machine(Data, Event, Int, Watch) {
  tazuna.machine(
    name: "watch",
    instances: fn(data: Data) { table.keys(data.tasks) },
    initial: Watching,
    on: fn(_ctx, _event) { tazuna.Stay },
    timers: tazuna.no_timers(),
    entry: fn(_ctx) { [] },
    invariants: [],
  )
}

fn invariants() -> List(tazuna.Rule(Data)) {
  [
    tazuna.rule("at most 2", fn(data: Data) { table.size(data.tasks) <= 2 }),
  ]
}

fn every_task_is_titled() -> tazuna.Deadline(Data, Event) {
  tazuna.deadline(
    name: "every task is titled",
    after: fn(_event: Event) { True },
    then: fn(_trigger: Event, event: Event) {
      case event {
        Added(_, t) -> t == "task"
      }
    },
    within: duration.milliseconds(0),
    at: fn(_data: Data, _trigger: Event) { option.None },
  )
}

fn task_table(data: Data) -> table.Table(Int, String) {
  data.tasks
}

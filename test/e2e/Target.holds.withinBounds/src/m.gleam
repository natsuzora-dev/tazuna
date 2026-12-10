import gleam/option.{None}
import tazuna.{type CommandContext}
import tazuna/duration
import tazuna/table.{type Table}

pub type Records {
  Records(tasks: Table(Int, String))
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
    tries: 100_000,
    budgets: tazuna.budgets(
      questions: tazuna.no_limit(),
      states: tazuna.no_limit(),
      transitions: tazuna.no_limit(),
    ),
    scopes: [
      tazuna.scope(
        service: tasks(),
        bounds: tazuna.bounds(at_most: 1, except: [
          tazuna.bound(of: tazuna.table_field(task_table), at_most: 2),
          tazuna.bound(of: tazuna.machine_instances(watch()), at_most: 2),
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

fn tasks() -> tazuna.Service(Records) {
  tazuna.service(
    name: "tasks",
    initial: Records(tasks: table.new()),
    apply: apply,
    declarations: [tazuna.declare_command(add())],
    subscriptions: [],
    machines: [tazuna.any_machine(watch())],
    reactions: [],
    invariants: invariants(),
    responses: [every_task_is_titled()],
    cascade: 1,
    scenarios: [],
  )
}

fn apply(ctx: tazuna.ApplyContext(Records), event: Event) -> Records {
  let records = ctx.records
  case event {
    Added(k, t) -> Records(tasks: table.insert(records.tasks, k, t))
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
    decide: fn(ctx: CommandContext(Records, Caller, Int)) {
      Ok([Added(ctx.input, "task")])
    },
    ensures: [],
  )
}

/// Its table of instances has no create, so the bounds name it by the machine.
fn watch() -> tazuna.Machine(Records, Event, Int, Watch) {
  tazuna.machine(
    name: "watch",
    instances: fn(records: Records) { table.keys(records.tasks) },
    initial: Watching,
    on: fn(_ctx, _event) { tazuna.Stay },
    timers: tazuna.no_timers(),
    effect: fn(_ctx) { [] },
    invariants: [],
  )
}

fn invariants() -> List(tazuna.Rule(Records)) {
  [
    tazuna.rule("at most 2", fn(records: Records) {
      table.size(records.tasks) <= 2
    }),
  ]
}

fn every_task_is_titled() -> tazuna.Response(Records, Event) {
  tazuna.response(
    name: "every task is titled",
    after: fn(_event: Event) { True },
    then: fn(_trigger: Event, event: Event) {
      case event {
        Added(_, t) -> t == "task"
      }
    },
    within: duration.milliseconds(0),
    deadline: fn(_records: Records, _trigger: Event) { None },
  )
}

fn task_table(records: Records) -> Table(Int, String) {
  records.tasks
}

import gleam/option
import tazuna
import tazuna/bag
import tazuna/table

pub type Data {
  Data(tasks: table.Table(Int, String), log: List(String))
}

pub type Event {
  Added(title: String)
}

pub type Caller {
  User
}

fn apply(ctx: tazuna.ApplyContext(Data), _e: Event) -> Data {
  let r = ctx.data
  r
}

fn add() -> tazuna.Command(
  Data,
  Event,
  Caller,
  String,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(c: tazuna.CommandContext(Data, Caller, String)) {
      Ok([Added(c.payload)])
    },
    ensures: [],
  )
}

/// A command no service of the spec declares.
fn stray() -> tazuna.Command(
  Data,
  Event,
  Caller,
  String,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(c: tazuna.CommandContext(Data, Caller, String)) {
      Ok([Added(c.payload)])
    },
    ensures: [],
  )
}

fn tasks(name: String) -> tazuna.Service(Data) {
  tazuna.service(
    name: name,
    initial: Data(tasks: table.new(), log: []),
    apply: apply,
    declarations: [tazuna.declare_command(add())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade_limit: 10,
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(tasks("tasks"))], externals: [])
}

pub fn model() -> tazuna.Model {
  tazuna.model(
    resource_limit: 50_000_000,
    try_limit: 100_000,
    budgets: tazuna.budgets(
      questions: option.None,
      states: option.None,
      steps_run: option.None,
    ),
    scopes: [
      tazuna.scope(
        service: tasks("tasks"),
        bounds: tazuna.bounds(max_items: 3, except: [
          tazuna.bound(of: task_table, max_items: 2),
          tazuna.bound(of: fn(r: Data) { r.log }, max_items: 2),
          tazuna.instances_bound(of: elsewhere(), max_items: 1),
        ]),
        explore: tazuna.explore(
          max_depth: 0,
          max_states: 1,
          advances: [],
          values: tazuna.values(
            ints: [],
            strings: ["a"],
            dates: [],
            outside_ids: 0,
          ),
          except: [
            tazuna.values_for(
              of: tazuna.command_input(stray()),
              values: tazuna.values(
                ints: [],
                strings: ["b"],
                dates: [],
                outside_ids: 0,
              ),
            ),
          ],
        ),
        search: tazuna.search(max_steps: 5),
      ),
    ],
  )
}

/// A model check passes, beside one it refuses: no subcommand runs the spec, even one that names this model.
pub fn fine() -> tazuna.Model {
  tazuna.model(
    resource_limit: 50_000_000,
    try_limit: 100_000,
    budgets: tazuna.budgets(
      questions: option.None,
      states: option.None,
      steps_run: option.None,
    ),
    scopes: [
      tazuna.scope(
        service: tasks("tasks"),
        bounds: tazuna.bounds(max_items: 2, except: []),
        explore: tazuna.explore(
          max_depth: 0,
          max_states: 1,
          advances: [],
          values: tazuna.values(
            ints: [],
            strings: ["a"],
            dates: [],
            outside_ids: 0,
          ),
          except: [],
        ),
        search: tazuna.search(max_steps: 1),
      ),
    ],
  )
}

fn task_table(data: Data) -> table.Table(Int, String) {
  data.tasks
}

/// Not written `fn(r) { r.field }`, so check cannot read which field it names.
fn first_table(data: Data) -> table.Table(Int, String) {
  case data {
    Data(tasks, ..) -> tasks
  }
}

/// A machine of no service of the spec.
fn elsewhere() -> tazuna.Machine(Data, Event, Int, Nil) {
  tazuna.machine(
    name: "elsewhere",
    instances: fn(_r: Data) { bag.from_list([]) },
    initial: Nil,
    on: fn(_ctx, _event) { tazuna.Stay },
    timers: tazuna.no_timers(),
    entry: fn(_ctx) { [] },
    invariants: [],
  )
}

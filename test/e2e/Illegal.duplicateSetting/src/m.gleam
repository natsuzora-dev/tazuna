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
      questions: tazuna.no_limit(),
      states: tazuna.no_limit(),
      transitions: tazuna.no_limit(),
    ),
    scopes: [
      tazuna.scope(
        service: tasks("tasks"),
        bounds: tazuna.bounds(max_items: 3, except: [
          tazuna.bound(of: tazuna.table_field(task_table), max_items: 2),
          tazuna.bound(
            of: tazuna.table_field(fn(r: Data) { r.tasks }),
            max_items: 1,
          ),
          tazuna.bound(
            of: tazuna.list_field(fn(r: Data) { r.log }),
            max_items: 2,
          ),
        ]),
        explore: tazuna.explore(
          max_depth: 0,
          max_states: 1,
          items_at_most: 3,
          advances: [],
          values: [
            tazuna.values(
              of: tazuna.command_input(add()),
              ints: [],
              strings: ["a"],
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

/// A model check passes, beside one it refuses: no subcommand runs the spec, even one that names this model.
pub fn fine() -> tazuna.Model {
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
        service: tasks("tasks"),
        bounds: tazuna.bounds(max_items: 2, except: []),
        explore: tazuna.explore(
          max_depth: 0,
          max_states: 1,
          items_at_most: 3,
          advances: [],
          values: [
            tazuna.values(
              of: tazuna.command_input(add()),
              ints: [],
              strings: ["a"],
              dates: [],
              outside_ids: 0,
            ),
          ],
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

import tazuna.{type CommandContext}
import tazuna/bag
import tazuna/table.{type Table}

pub type Records {
  Records(tasks: Table(Int, String), log: List(String))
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

fn add() -> tazuna.Command(
  Records,
  Event,
  Caller,
  String,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "add",
    callers: tazuna.outside(User, []),
    accepts: [],
    decide: fn(c: CommandContext(Records, Caller, String)) {
      Ok([Added(c.input)])
    },
    ensures: [],
  )
}

fn tasks(name: String) -> tazuna.Service(Records) {
  tazuna.service(
    name: name,
    initial: Records(tasks: table.new(), log: []),
    apply: apply,
    declarations: [tazuna.declare_command(add())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [],
    responses: [],
    cascade: 10,
    scenarios: [],
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(tasks("tasks"))], externals: [])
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
        service: tasks("tasks"),
        bounds: tazuna.bounds(at_most: 3, except: [
          tazuna.bound(of: tazuna.table_field(task_table), at_most: 2),
          tazuna.bound(
            of: tazuna.table_field(fn(r: Records) { r.tasks }),
            at_most: 1,
          ),
          tazuna.bound(of: tazuna.table_field(first_table), at_most: 1),
          tazuna.bound(
            of: tazuna.list_field(fn(r: Records) { r.log }),
            at_most: 2,
          ),
          tazuna.bound(of: tazuna.machine_instances(elsewhere()), at_most: 1),
        ]),
        explore: tazuna.explore(
          depth: 0,
          states: 1,
          items_at_most: 3,
          waits: [],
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
        search: tazuna.search(steps: 5),
      ),
    ],
  )
}

/// A model check passes, beside one it refuses: no subcommand runs the spec, even one that names this model.
pub fn fine() -> tazuna.Model {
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
        service: tasks("tasks"),
        bounds: tazuna.bounds(at_most: 2, except: []),
        explore: tazuna.explore(
          depth: 0,
          states: 1,
          items_at_most: 3,
          waits: [],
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
        search: tazuna.search(steps: 1),
      ),
    ],
  )
}

fn task_table(records: Records) -> Table(Int, String) {
  records.tasks
}

/// Not written `fn(r) { r.field }`, so check cannot read which field it names.
fn first_table(records: Records) -> Table(Int, String) {
  case records {
    Records(tasks, ..) -> tasks
  }
}

/// A machine of no service of the spec.
fn elsewhere() -> tazuna.Machine(Records, Event, Int, Nil) {
  tazuna.machine(
    name: "elsewhere",
    instances: fn(_r: Records) { bag.from_list([]) },
    initial: Nil,
    on: fn(_ctx, _event) { tazuna.Stay },
    timers: tazuna.no_timers(),
    effect: fn(_ctx) { [] },
    invariants: [],
  )
}

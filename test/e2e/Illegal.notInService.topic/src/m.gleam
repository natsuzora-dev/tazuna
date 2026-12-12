import gleam/option
import tazuna
import tazuna/table

pub type Data {
  Data(tasks: table.Table(Int, String))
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

fn add() -> tazuna.Command(Data, Event, Caller, String, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(c: tazuna.CommandContext(Data, Caller, String)) {
      Ok([Added(c.payload)])
    },
    ensures: [],
  )
}

/// The clock's ticks, which the service subscribes to.
fn tick() -> tazuna.Topic(String) {
  tazuna.topic()
}

/// The clock's alarms, which the service does not subscribe to: the model's `values_for` below names them.
fn alarm() -> tazuna.Topic(String) {
  tazuna.topic()
}

fn tasks(name: String) -> tazuna.Service(Data) {
  tazuna.service(
    name: name,
    initial: Data(tasks: table.new()),
    apply: apply,
    declarations: [tazuna.declare_command(add())],
    subscriptions: [
      tazuna.subscribe(to: tick(), wrap: fn(t: String) { Added(t) }),
    ],
    machines: [],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade_limit: 10,
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(tasks("tasks"))], externals: [
    tazuna.external(name: "clock", declarations: [
      tazuna.declare_topic(tick()),
      tazuna.declare_topic(alarm()),
    ]),
  ])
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
          except: [
            tazuna.values_for(
              of: tazuna.topic_input(alarm()),
              values: tazuna.values(
                ints: [],
                strings: ["b"],
                dates: [],
                outside_ids: 0,
              ),
            ),
          ],
        ),
        search: tazuna.search(max_steps: 1),
      ),
    ],
  )
}

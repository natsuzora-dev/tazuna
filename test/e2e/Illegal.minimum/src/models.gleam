import gleam/option
import tazuna
import tazuna/duration

pub type Data {
  Data(total: Int)
}

pub type Event {
  Added(amount: Int)
}

pub type Caller {
  User
}

fn apply(ctx: tazuna.ApplyContext(Data), e: Event) -> Data {
  let r = ctx.data
  case e {
    Added(n) -> Data(total: r.total + n)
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
    decide: fn(c: tazuna.CommandContext(Data, Caller, Int)) {
      Ok([Added(c.payload)])
    },
    ensures: [],
  )
}

fn counter() -> tazuna.Service(Data) {
  tazuna.service(
    name: "counter",
    initial: Data(total: 0),
    apply: apply,
    declarations: [tazuna.declare_command(add())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade_limit: 1,
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [])
}

pub fn model() -> tazuna.Model {
  tazuna.model(
    resource_limit: 0,
    try_limit: 0,
    budgets: tazuna.budgets(
      questions: option.Some(-1),
      states: option.None,
      steps_run: option.None,
    ),
    scopes: [
      tazuna.scope(
        service: counter(),
        bounds: tazuna.bounds(max_items: -1, except: []),
        explore: tazuna.explore(
          max_depth: 1,
          max_states: 0,
          advances: [duration.milliseconds(5), duration.milliseconds(0)],
          values: tazuna.values(
            ints: [],
            strings: [],
            dates: [],
            outside_ids: -1,
          ),
          except: [
            tazuna.values_for(
              of: tazuna.command_input(add()),
              values: tazuna.values(
                ints: [1],
                strings: [],
                dates: [],
                outside_ids: -2,
              ),
            ),
          ],
        ),
        search: tazuna.search(max_steps: 0),
      ),
    ],
  )
}

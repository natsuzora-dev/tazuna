import gleam/option
import tazuna

pub type Data {
  Data(a: Int, b: Int, c: Int)
}

pub type Event {
  Set(a: Int, b: Int, c: Int)
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(cubes())], externals: [])
}

pub fn model() -> tazuna.Model {
  tazuna.model(
    resource_limit: 20_000,
    try_limit: 100_000,
    budgets: tazuna.budgets(
      questions: option.None,
      states: option.None,
      steps_run: option.None,
    ),
    scopes: [
      tazuna.scope(
        service: cubes(),
        bounds: tazuna.bounds(max_items: 1, except: []),
        explore: tazuna.explore(
          max_depth: 0,
          max_states: 1,
          advances: [],
          values: tazuna.values(
            ints: [],
            strings: [],
            dates: [],
            outside_ids: 0,
          ),
          except: [],
        ),
        search: tazuna.search(max_steps: 5),
      ),
    ],
  )
}

/// Only a sum of two positive cubes that is a cube passes set's rules, and none is: the solver gives up on whether a
/// step is accepted or refused by the cube sum rule, so those targets are undecided, while a step refused as not
/// positive has a model.
fn cubes() -> tazuna.Service(Data) {
  tazuna.service(
    name: "cubes",
    initial: Data(a: 1, b: 1, c: 1),
    apply: apply,
    declarations: [tazuna.declare_command(set())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade_limit: 1,
  )
}

fn apply(_ctx: tazuna.ApplyContext(Data), event: Event) -> Data {
  case event {
    Set(a, b, c) -> Data(a: a, b: b, c: c)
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
      tazuna.rule("cube_sum", fn(x: #(Int, Int, Int)) {
        x.0 * x.0 * x.0 + x.1 * x.1 * x.1 == x.2 * x.2 * x.2
      }),
    ],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, #(Int, Int, Int))) {
      Ok([Set(ctx.payload.0, ctx.payload.1, ctx.payload.2)])
    },
    ensures: [],
  )
}

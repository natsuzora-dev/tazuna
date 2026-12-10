import tazuna.{type CommandContext}

pub type Records {
  Records(a: Int, b: Int, c: Int)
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
    ],
  )
}

/// Only a sum of two positive cubes that is a cube passes set's rules, and none is: the solver gives up on whether a
/// step is accepted or refused by the cube sum rule, so those targets are undecided, while a step refused as not
/// positive has a model.
fn cubes() -> tazuna.Service(Records) {
  tazuna.service(
    name: "cubes",
    initial: Records(a: 1, b: 1, c: 1),
    apply: apply,
    declarations: [tazuna.declare_command(set())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [],
    responses: [],
    cascade: 1,
    scenarios: [],
  )
}

fn apply(_ctx: tazuna.ApplyContext(Records), event: Event) -> Records {
  case event {
    Set(a, b, c) -> Records(a: a, b: b, c: c)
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
      tazuna.rule("cube sum", fn(x: #(Int, Int, Int)) {
        x.0 * x.0 * x.0 + x.1 * x.1 * x.1 == x.2 * x.2 * x.2
      }),
    ],
    decide: fn(ctx: CommandContext(Records, Caller, #(Int, Int, Int))) {
      Ok([Set(ctx.input.0, ctx.input.1, ctx.input.2)])
    },
    ensures: [],
  )
}

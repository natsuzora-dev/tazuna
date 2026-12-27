import gleam/option
import tazuna

pub type Data {
  Data(count: Int)
}

pub type Event {
  Added
  Tripled
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [])
}

pub fn model() -> tazuna.Model {
  // The resource limit is this low so that a cube is left open and splits, so the
  // case runs search's split path and the certificate that covers it.
  // test/determinism/check runs it at the default limit too, where no cube splits,
  // and compares the two.
  tazuna.model(
    resource_limit: 900,
    try_limit: 100_000,
    budgets: tazuna.budgets(
      questions: option.Some(100),
      states: option.None,
      steps_run: option.None,
    ),
    scopes: [
      tazuna.scope(
        service: counter(),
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
        search: tazuna.search(max_steps: 3),
      ),
    ],
  )
}

fn counter() -> tazuna.Service(Data) {
  tazuna.service(
    name: "counter",
    initial: Data(count: 0),
    apply: apply,
    declarations: [
      tazuna.declare_command(add()),
      tazuna.declare_command(triple()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: invariants(),
    deadlines: [],
    cascade_limit: 1,
  )
}

fn apply(ctx: tazuna.ApplyContext(Data), event: Event) -> Data {
  let data = ctx.data
  case event {
    Added -> Data(count: data.count + 1)
    Tripled -> Data(count: data.count * 3)
  }
}

fn add() -> tazuna.Command(Data, Event, Caller, Nil, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(_ctx: tazuna.CommandContext(Data, Caller, Nil)) { Ok([Added]) },
    ensures: [],
  )
}

fn triple() -> tazuna.Command(Data, Event, Caller, Nil, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(_ctx: tazuna.CommandContext(Data, Caller, Nil)) { Ok([Tripled]) },
    ensures: [],
  )
}

fn invariants() -> List(tazuna.Rule(Data)) {
  [tazuna.rule("not_seven", fn(data: Data) { data.count != 7 })]
}

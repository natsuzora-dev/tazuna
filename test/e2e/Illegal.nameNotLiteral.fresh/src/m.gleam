import gleam/option
import tazuna

pub type Data {
  Data(total: Int)
}

pub type Event {
  Added(amount: Int)
  Tagged(id: tazuna.Id)
}

pub type Caller {
  User
}

fn apply(ctx: tazuna.ApplyContext(Data), e: Event) -> Data {
  let r = ctx.data
  case e {
    Added(n) -> Data(total: r.total + n)
    Tagged(_) -> r
  }
}

fn retag() -> tazuna.Command(
  Data,
  Event,
  Caller,
  Nil,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(c: tazuna.CommandContext(Data, Caller, Nil)) {
      Ok([Tagged(tazuna.fresh(c.fresh, "tag"))])
    },
    ensures: [],
  )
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
      Ok([Added(1), Tagged(tazuna.fresh(c.fresh, "tag"))])
    },
    ensures: [
      tazuna.rule("tags_differ", fn(after: tazuna.After(Data, Caller, String)) {
        tazuna.fresh(after.ctx.fresh, "tag")
        != tazuna.fresh(after.ctx.fresh, after.ctx.payload)
      }),
    ],
  )
}

fn counter() -> tazuna.Service(Data) {
  tazuna.service(
    name: "counter",
    initial: Data(total: 0),
    apply: apply,
    declarations: [
      tazuna.declare_command(add()),
      tazuna.declare_command(retag()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [
      tazuna.rule("not_negative", fn(r: Data) {
        let total = r.total
        total >= 0
      }),
      tazuna.rule("under_100", fn(r: Data) {
        let total = r.total
        total < 100
      }),
    ],
    deadlines: [],
    cascade_limit: 1,
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [])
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
        search: tazuna.search(max_steps: 5),
      ),
    ],
  )
}

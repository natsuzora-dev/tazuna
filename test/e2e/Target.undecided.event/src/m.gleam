import gleam/option
import tazuna

pub type Data {
  Data(total: Int)
}

pub type Event {
  Ticked(amount: Int)
}

fn apply(ctx: tazuna.ApplyContext(Data), e: Event) -> Data {
  let r = ctx.data
  case e {
    Ticked(_) ->
      case r.total == 3 {
        True -> Data(total: 20)
        False -> r
      }
  }
}

/// The source's ticks: a tick moves a total of 3, which no run reaches, to 20.
fn ticks() -> tazuna.Topic(Int) {
  tazuna.topic()
}

fn counter() -> tazuna.Service(Data) {
  tazuna.service(
    name: "counter",
    initial: Data(total: 0),
    apply: apply,
    declarations: [],
    subscriptions: [
      tazuna.subscribe(to: ticks(), wrap: fn(n: Int) { Ticked(n) }),
    ],
    machines: [],
    reactions: [],
    invariants: [
      tazuna.rule("below_ten", fn(data: Data) { data.total < 10 }),
    ],
    deadlines: [],
    cascade_limit: 1,
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [
    tazuna.external(name: "source", declarations: [
      tazuna.declare_topic(ticks()),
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
        service: counter(),
        bounds: tazuna.bounds(max_items: 1, except: []),
        explore: tazuna.explore(
          max_depth: 0,
          max_states: 1,
          advances: [],
          values: tazuna.values(
            ints: [1],
            strings: [],
            dates: [],
            outside_ids: 0,
          ),
          except: [],
        ),
        search: tazuna.search(max_steps: 2),
      ),
    ],
  )
}

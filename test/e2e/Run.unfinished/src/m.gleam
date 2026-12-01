import gleam/option.{None}
import tazuna.{type CommandContext}
import tazuna/duration

pub type Records {
  Records(total: Int)
}

pub type Event {
  Added(amount: Int)
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.erase_service(counter())], externals: [])
}

pub fn model() -> tazuna.Model {
  tazuna.model(resource_limit: 50_000_000, budgets: [], scopes: [
    tazuna.scope(
      service: counter(),
      creates: [],
      others_at_most: 1,
      steps: 5,
      explore_depth: 0,
      explore_states: 1,
      waits: [],
      values: [],
    ),
  ])
}

fn counter() -> tazuna.Service(Records) {
  tazuna.service(
    name: "counter",
    init: Records(total: 0),
    apply: apply,
    subscribes: [],
    declares: [tazuna.declare_command(add())],
    machines: [],
    reactions: [],
    invariants: invariants,
    responses: [an_add_shows_its_own_amount()],
    cascade: 1,
    scenarios: [],
  )
}

fn apply(ctx: tazuna.ApplyContext(Records), event: Event) -> Records {
  let records = ctx.records
  case event {
    Added(n) -> Records(total: records.total + n)
  }
}

fn add() -> tazuna.Command(Records, Event, Caller, Int, tazuna.Never) {
  tazuna.command(
    name: "add",
    callers: [tazuna.Outside(User)],
    accepts: fn(n: Int) { [#("positive", n > 0)] },
    decide: fn(ctx: CommandContext(Records, Caller, Int)) {
      Ok([Added(ctx.input)])
    },
    ensures: fn(ctx: CommandContext(Records, Caller, Int), records: Records) {
      [#("grows", records.total > ctx.records.total)]
    },
  )
}

fn invariants(records: Records) -> tazuna.Rules {
  [#("not negative", records.total >= 0)]
}

fn an_add_shows_its_own_amount() -> tazuna.Response(Records, Event) {
  tazuna.response(
    name: "an add shows its own amount",
    after: fn(_event) { True },
    then: fn(trigger, event) { trigger == event },
    within: duration.milliseconds(0),
    deadline: fn(_records: Records, _trigger: Event) { None },
  )
}

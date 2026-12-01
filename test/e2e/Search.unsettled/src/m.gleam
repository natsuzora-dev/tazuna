import tazuna.{type CommandContext}

pub type Records {
  Records(count: Int)
}

pub type Event {
  Added
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.erase_service(counter())], externals: [])
}

pub fn model() -> tazuna.Model {
  // The resource limit is this low so that depth 3's break cube is left open and
  // splits into two cubes, each unsat, so the case runs search's split path and the
  // certificate that covers it. The questions line shows the split: at 50_000_000,
  // where no cube splits, the run sends two questions fewer, the cubes the split
  // makes, and prints the same lines otherwise.
  tazuna.model(
    resource_limit: 1700,
    budgets: [tazuna.questions(at_most: 100)],
    scopes: [
      tazuna.scope(
        service: counter(),
        creates: [],
        others_at_most: 1,
        steps: 3,
        explore_depth: 0,
        explore_states: 1,
        waits: [],
        values: [],
      ),
    ],
  )
}

fn counter() -> tazuna.Service(Records) {
  tazuna.service(
    name: "counter",
    init: Records(count: 0),
    apply: apply,
    subscribes: [],
    declares: [tazuna.declare_command(add())],
    machines: [],
    reactions: [],
    invariants: invariants,
    responses: [],
    cascade: 1,
    scenarios: [],
  )
}

fn apply(ctx: tazuna.ApplyContext(Records), event: Event) -> Records {
  let records = ctx.records
  case event {
    Added -> Records(count: records.count + 1)
  }
}

fn add() -> tazuna.Command(Records, Event, Caller, Nil, tazuna.Never) {
  tazuna.command(
    name: "add",
    callers: [tazuna.Outside(User)],
    accepts: fn(_n) { [] },
    decide: fn(_ctx: CommandContext(Records, Caller, Nil)) { Ok([Added]) },
    ensures: fn(_ctx, _records) { [] },
  )
}

fn invariants(records: Records) -> tazuna.Rules {
  [#("not seven", records.count != 7)]
}

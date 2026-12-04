import tazuna.{type CommandContext}

pub type Records {
  Records(total: Int)
}

pub type Event {
  Added(amount: Int)
}

pub type Tallied {
  Counted(amount: Int)
}

pub type Caller {
  User
}

fn apply(ctx: tazuna.ApplyContext(Records), e: Event) -> Records {
  let r = ctx.records
  case e {
    Added(n) -> Records(total: r.total + n)
  }
}

fn add() -> tazuna.Command(Records, Event, Caller, Int, tazuna.Never) {
  tazuna.command(
    name: "add",
    callers: [tazuna.Outside(User)],
    accepts: fn(n: Int) { [#("positive", n > 0)] },
    decide: fn(c: CommandContext(Records, Caller, Int)) { Ok([Added(c.input)]) },
    ensures: fn(c: CommandContext(Records, Caller, Int), r: Records) {
      [#("grows", r.total > c.records.total)]
    },
  )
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
    invariants: fn(r: Records) { [#("not negative", r.total >= 0)] },
    responses: [],
    cascade: 1,
    scenarios: [],
  )
}

fn tally_apply(ctx: tazuna.ApplyContext(Records), e: Tallied) -> Records {
  let r = ctx.records
  case e {
    Counted(n) -> Records(total: r.total + n)
  }
}

fn tally_add() -> tazuna.Command(Records, Tallied, Caller, Int, tazuna.Never) {
  tazuna.command(
    name: "add",
    callers: [tazuna.Outside(User)],
    accepts: fn(n: Int) { [#("positive", n > 0)] },
    decide: fn(c: CommandContext(Records, Caller, Int)) {
      Ok([Counted(c.input)])
    },
    ensures: fn(_c: CommandContext(Records, Caller, Int), _r: Records) { [] },
  )
}

fn tally() -> tazuna.Service(Records) {
  tazuna.service(
    name: "tally",
    init: Records(total: 0),
    apply: tally_apply,
    subscribes: [],
    declares: [tazuna.declare_command(tally_add())],
    machines: [],
    reactions: [],
    invariants: fn(_r: Records) { [] },
    responses: [],
    cascade: 1,
    scenarios: [],
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [tazuna.erase_service(counter()), tazuna.erase_service(tally())],
    externals: [],
  )
}

pub fn model() -> tazuna.Model {
  tazuna.model(
    resource_limit: 50_000_000,
    budgets: [tazuna.states(at_most: 10), tazuna.states(at_most: 20)],
    scopes: [
      tazuna.scope(
        service: tally(),
        collections_at_most: 1,
        bounds: [],
        steps: 1,
        explore: tazuna.explore(depth: 0, states: 1, waits: [], values: [
          tazuna.values(of: tazuna.command_input(add()), try: [tazuna.ints([1])]),
        ]),
      ),
    ],
  )
}

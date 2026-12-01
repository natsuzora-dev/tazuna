import tazuna.{type CommandContext}

pub type Records {
  Records(total: Int)
}

pub type Event {
  Added(amount: Int)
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
    decide: fn(c: CommandContext(Records, Int, Caller)) { Ok([Added(c.input)]) },
    ensures: fn(c: CommandContext(Records, Int, Caller), r: Records) {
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

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.erase_service(counter())], externals: [])
}

pub fn model() -> tazuna.Model {
  tazuna.model(
    resource_limit: 50_000_000,
    budgets: [
      tazuna.questions(at_most: 100),
      tazuna.states(at_most: 100),
      tazuna.transitions(at_most: 100),
      tazuna.undecided(at_most: 0),
    ],
    scopes: [
      tazuna.scope(
        service: counter(),
        creates: [],
        others_at_most: 1,
        steps: 5,
        explore_depth: 2,
        explore_states: 100,
        waits: [],
        values: [
          tazuna.values(of: tazuna.declare_command(add()), try: [
            tazuna.ints([1]),
          ]),
        ],
      ),
    ],
  )
}

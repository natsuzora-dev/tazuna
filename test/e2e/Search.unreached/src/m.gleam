import tazuna.{type CommandContext}

pub type Records {
  Records(count: Int)
}

pub type Event {
  Added(amount: Int)
}

pub type Caller {
  User
}

pub type Rejection {
  Full
}

fn send() -> tazuna.ExternalCommand(Int, Nil, Nil) {
  tazuna.external_command(name: "send")
}

fn apply(ctx: tazuna.ApplyContext(Records), e: Event) -> Records {
  let r = ctx.records
  case e {
    Added(_) -> Records(count: r.count + 1)
  }
}

fn add() -> tazuna.Command(Records, Event, Caller, Int, Rejection) {
  tazuna.command(
    name: "add",
    callers: [tazuna.Outside(User)],
    accepts: fn(n: Int) { [#("positive", n > 0)] },
    decide: fn(c: CommandContext(Records, Int, Caller)) {
      use <- tazuna.require(c.records.count < 4, Full)
      Ok([Added(c.input)])
    },
    ensures: fn(c: CommandContext(Records, Int, Caller), r: Records) {
      [#("grows", r.count > c.records.count)]
    },
  )
}

fn notify() -> tazuna.Reaction(Records, Event) {
  tazuna.reaction(
    name: "notify",
    react: fn(_c: tazuna.ReactionContext(Records), e: Event) {
      case e {
        Added(n) -> [
          tazuna.request_command(command: send(), input: n, on_answer: fn(_a) {
            []
          }),
        ]
      }
    },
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
    reactions: [notify()],
    invariants: fn(r: Records) { [#("not negative", r.count >= 0)] },
    responses: [],
    cascade: 1,
    scenarios: [],
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.erase_service(counter())], externals: [
    tazuna.external(name: "mail", declares: [
      tazuna.declare_external_command(send()),
    ]),
  ])
}

pub fn model() -> tazuna.Model {
  // The resource limit is this low so that depth 3's cube of `add` is left open and
  // splits into three cubes, each unsat, so the case runs search's split path and the
  // certificate that covers it. The questions line shows the split: at 50_000_000,
  // where no cube splits, the run sends three questions fewer, the cubes the split
  // makes, and prints the same lines otherwise.
  tazuna.model(
    resource_limit: 12_000,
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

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

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [
    tazuna.external(owner: Mail, name: "mail", declarations: [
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
    tries: 100_000,
    budgets: tazuna.budgets(
      questions: tazuna.at_most(100),
      states: tazuna.no_limit(),
      transitions: tazuna.no_limit(),
    ),
    scopes: [
      tazuna.scope(
        service: counter(),
        bounds: tazuna.bounds(at_most: 1, except: []),
        explore: tazuna.explore(
          depth: 0,
          states: 1,
          items_at_most: 1,
          waits: [],
          values: [],
        ),
        search: tazuna.search(steps: 3),
      ),
    ],
  )
}

fn counter() -> tazuna.Service(Records) {
  tazuna.service(
    name: "counter",
    initial: Records(count: 0),
    apply: apply,
    declarations: [tazuna.declare_command(add())],
    subscriptions: [],
    machines: [],
    reactions: [notify()],
    invariants: invariants(),
    deadlines: [],
    cascade: 1,
    scenarios: [],
  )
}

fn apply(ctx: tazuna.ApplyContext(Records), event: Event) -> Records {
  let records = ctx.records
  case event {
    Added(_) -> Records(count: records.count + 1)
  }
}

fn add() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Int,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "add",
    callers: tazuna.outside(User, []),
    accepts: [tazuna.rule("positive", fn(n: Int) { n > 0 })],
    decide: fn(ctx: CommandContext(Records, Caller, Int)) {
      use <- tazuna.require(ctx.records.count < 4, Full)
      Ok([Added(ctx.input)])
    },
    ensures: [
      tazuna.rule("grows", fn(after: tazuna.After(Records, Caller, Int)) {
        after.records.count > after.ctx.records.count
      }),
    ],
  )
}

fn notify() -> tazuna.Reaction(Records, Event) {
  tazuna.reaction(
    name: "notify",
    react: fn(_ctx: tazuna.ReactionContext(Records), event: Event) {
      case event {
        Added(n) -> [
          tazuna.request_command(
            command: send(),
            input: n,
            on_answer: fn(_answer) { [] },
          ),
        ]
      }
    },
  )
}

fn invariants() -> List(tazuna.Rule(Records)) {
  [tazuna.rule("not negative", fn(records: Records) { records.count >= 0 })]
}

fn send() -> tazuna.ExternalCommand(Mail, Int, Nil, Nil) {
  tazuna.external_command(name: "send")
}

pub type Mail {
  Mail
}

//// Two externals each have a command `send` of one type, defined in its own
//// module: a request line names the external it goes to.

import east
import tazuna
import west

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
    tazuna.external(name: "east", declarations: [
      tazuna.declare_external_command(east.send()),
    ]),
    tazuna.external(name: "west", declarations: [
      tazuna.declare_external_command(west.send()),
    ]),
  ])
}

pub fn model() -> tazuna.Model {
  tazuna.model(
    resource_limit: 50_000_000,
    tries: 100_000,
    budgets: tazuna.budgets(
      questions: tazuna.no_limit(),
      states: tazuna.no_limit(),
      transitions: tazuna.no_limit(),
    ),
    scopes: [
      tazuna.scope(
        service: counter(),
        bounds: tazuna.bounds(at_most: 2, except: []),
        explore: tazuna.explore(
          depth: 2,
          states: 100,
          items_at_most: 1,
          waits: [],
          values: [
            tazuna.values(
              of: tazuna.command_input(add()),
              ints: [1],
              strings: [],
              dates: [],
              outside_ids: 0,
            ),
          ],
        ),
        search: tazuna.search(steps: 1),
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
    callers: tazuna.outside(User, []),
    accepts: [tazuna.rule("positive", fn(n: Int) { n > 0 })],
    decide: fn(ctx: tazuna.CommandContext(Records, Caller, Int)) {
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
            command: east.send(),
            input: n,
            on_answer: fn(_answer) { [] },
          ),
          tazuna.request_command(
            command: west.send(),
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

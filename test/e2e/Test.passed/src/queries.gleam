//// `ask` makes the reaction `on_asked` run the service's own query `count` within the step, and ask the external
//// `ledger` for a number, which the scenario answers with `step_answer_query`.

import tazuna.{type CommandContext, type QueryContext}

pub type Records {
  Records(asks: Int, counted: Int, looked_up: Int)
}

pub type Event {
  Asked
  Counted(n: Int)
  LookedUp(n: Int)
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(asker())], externals: [
    tazuna.external(name: "ledger", declarations: [
      tazuna.declare_external_query(lookup()),
    ]),
  ])
}

fn asker() -> tazuna.Service(Records) {
  tazuna.service(
    name: "asker",
    initial: Records(asks: 0, counted: 0, looked_up: 0),
    apply: apply,
    declarations: [
      tazuna.declare_command(ask()),
      tazuna.declare_query(count()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [on_asked()],
    invariants: fn(_records: Records) { [] },
    responses: [],
    cascade: 3,
    scenarios: [asking()],
  )
}

fn apply(ctx: tazuna.ApplyContext(Records), event: Event) -> Records {
  let records = ctx.records
  case event {
    Asked -> Records(..records, asks: records.asks + 1)
    Counted(n) -> Records(..records, counted: n)
    LookedUp(n) -> Records(..records, looked_up: n)
  }
}

fn ask() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Nil,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "ask",
    callers: tazuna.outside(User, []),
    accepts: fn(_input: Nil) { [] },
    decide: fn(_ctx: CommandContext(Records, Caller, Nil)) { Ok([Asked]) },
    ensures: fn(_ctx: CommandContext(Records, Caller, Nil), _records: Records) {
      []
    },
  )
}

fn count() -> tazuna.Query(Records, Caller, Nil, Int, tazuna.Sendable) {
  tazuna.query(
    name: "count",
    callers: tazuna.own(),
    accepts: fn(_input: Nil) { [] },
    resolve: fn(ctx: QueryContext(Records, Caller, Nil)) { ctx.records.asks },
  )
}

fn lookup() -> tazuna.ExternalQuery(Int, Int) {
  tazuna.external_query(name: "lookup", ensures: fn(_input: Int, _output: Int) {
    []
  })
}

fn on_asked() -> tazuna.Reaction(Records, Event) {
  tazuna.reaction(
    name: "on_asked",
    react: fn(ctx: tazuna.ReactionContext(Records), event: Event) {
      case event {
        Asked -> [
          tazuna.send_query(query: count(), input: Nil, on_answer: fn(n) {
            [Counted(n)]
          }),
          tazuna.request_query(
            query: lookup(),
            input: ctx.records.asks,
            on_answer: fn(n) { [LookedUp(n)] },
          ),
        ]
        _ -> []
      }
    },
  )
}

fn asking() -> tazuna.Scenario(Records, Event, Caller) {
  tazuna.scenario(name: "asking", steps: [
    tazuna.step_command(command: ask(), caller: User, input: Nil),
    tazuna.step_answer_query(
      query: lookup(),
      requester: tazuna.from_reaction(reaction: on_asked()),
      with: 7,
    ),
  ])
}

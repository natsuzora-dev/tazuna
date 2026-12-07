import tazuna.{type CommandContext}
import tazuna/duration

pub type Records {
  Records(asked: Int, score: Int)
}

pub type Event {
  Asked(amount: Int)
  Scored(score: Int)
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(scorer())], externals: [
    tazuna.external(name: "bureau", declarations: [
      tazuna.declare_external_query(score()),
    ]),
  ])
}

pub fn model() -> tazuna.Model {
  tazuna.model(resource_limit: 50_000_000, budgets: [], scopes: [
    tazuna.scope(
      service: scorer(),
      bounds: tazuna.bounds(at_most: 1, except: []),
      explore: tazuna.explore(
        depth: 2,
        states: 100,
        items_at_most: 1,
        waits: [duration.milliseconds(5)],
        values: [
          tazuna.values(of: tazuna.command_input(ask()), try: [tazuna.ints([1])]),
          tazuna.values(of: tazuna.external_query_input(score()), try: [
            tazuna.ints([1000]),
          ]),
        ],
      ),
      search: tazuna.search(steps: 3),
    ),
  ])
}

fn scorer() -> tazuna.Service(Records) {
  tazuna.service(
    name: "scorer",
    initial: Records(asked: 0, score: 0),
    apply: apply,
    declarations: [tazuna.declare_command(ask())],
    subscriptions: [],
    machines: [],
    reactions: [lookup()],
    invariants: fn(_r: Records) { [] },
    responses: [],
    cascade: 2,
    scenarios: [],
  )
}

fn apply(ctx: tazuna.ApplyContext(Records), event: Event) -> Records {
  case event {
    Asked(n) -> Records(..ctx.records, asked: ctx.records.asked + n)
    Scored(s) -> Records(..ctx.records, score: s)
  }
}

fn ask() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "ask",
    callers: tazuna.outside(User, []),
    accepts: fn(n: Int) { [#("positive", n > 0)] },
    decide: fn(ctx: CommandContext(Records, Caller, Int)) {
      Ok([Asked(ctx.input)])
    },
    ensures: fn(_ctx: CommandContext(Records, Caller, Int), _records: Records) {
      []
    },
  )
}

fn score() -> tazuna.ExternalQuery(Int, Int) {
  tazuna.external_query(name: "score", ensures: fn(_amount: Int, s: Int) {
    [#("at most 100", s <= 100)]
  })
}

fn lookup() -> tazuna.Reaction(Records, Event) {
  tazuna.reaction(name: "lookup", react: fn(_ctx, event) {
    case event {
      Asked(n) -> [
        tazuna.request_query(query: score(), input: n, on_answer: fn(s) {
          [Scored(s)]
        }),
      ]
      Scored(_) -> []
    }
  })
}

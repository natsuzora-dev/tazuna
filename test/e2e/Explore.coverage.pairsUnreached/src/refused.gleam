import tazuna
import tazuna/duration

pub type Data {
  Data(asked: Int, score: Int)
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
  tazuna.model(
    resource_limit: 50_000_000,
    try_limit: 100_000,
    budgets: tazuna.budgets(
      questions: tazuna.no_limit(),
      states: tazuna.no_limit(),
      transitions: tazuna.no_limit(),
    ),
    scopes: [
      tazuna.scope(
        service: scorer(),
        bounds: tazuna.bounds(max_items: 1, except: []),
        explore: tazuna.explore(
          max_depth: 2,
          max_states: 100,
          items_at_most: 1,
          advances: [duration.milliseconds(5)],
          values: [
            tazuna.values(
              of: tazuna.command_input(ask()),
              ints: [1],
              strings: [],
              dates: [],
              outside_ids: 0,
            ),
            tazuna.values(
              of: tazuna.external_query_input(score()),
              ints: [1000],
              strings: [],
              dates: [],
              outside_ids: 0,
            ),
          ],
        ),
        search: tazuna.search(max_steps: 3),
      ),
    ],
  )
}

fn scorer() -> tazuna.Service(Data) {
  tazuna.service(
    name: "scorer",
    initial: Data(asked: 0, score: 0),
    apply: apply,
    declarations: [tazuna.declare_command(ask())],
    subscriptions: [],
    machines: [],
    reactions: [lookup()],
    invariants: [],
    deadlines: [],
    cascade_limit: 2,
  )
}

fn apply(ctx: tazuna.ApplyContext(Data), event: Event) -> Data {
  case event {
    Asked(n) -> Data(..ctx.data, asked: ctx.data.asked + n)
    Scored(s) -> Data(..ctx.data, score: s)
  }
}

fn ask() -> tazuna.Command(
  Data,
  Event,
  Caller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [tazuna.rule("positive", fn(n: Int) { n > 0 })],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, Int)) {
      Ok([Asked(ctx.payload)])
    },
    ensures: [],
  )
}

fn score() -> tazuna.ExternalQuery(Int, Int) {
  tazuna.external_query(ensures: fn(_amount: Int, s: Int) { s <= 100 })
}

fn lookup() -> tazuna.Reaction(Data, Event) {
  tazuna.reaction(name: "lookup", react: fn(_ctx, event) {
    case event {
      Asked(n) -> [
        tazuna.request_external_query(
          query: score(),
          payload: n,
          on_response: fn(s) { [Scored(s)] },
        ),
      ]
      Scored(_) -> []
    }
  })
}

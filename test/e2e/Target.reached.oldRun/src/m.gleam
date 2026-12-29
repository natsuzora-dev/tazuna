import tazuna

pub type Data {
  Data(total: Int)
}

pub type Event {
  Added(amount: Int)
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [
    tazuna.external(name: "mail", declarations: [
      tazuna.declare_external_command(send()),
    ]),
  ])
}

pub fn model() -> tazuna.Model {
  tazuna.model(resource_limit: 50_000_000, try_limit: 100_000, scopes: [
    tazuna.scope(
      service: counter(),
      bounds: tazuna.bounds(max_items: 1, except: []),
      explore: tazuna.explore(
        advances: [],
        values: tazuna.values(ints: [], strings: [], dates: [], outside_ids: 0),
        except: [],
      ),
    ),
  ])
}

fn counter() -> tazuna.Service(Data) {
  tazuna.service(
    name: "counter",
    initial: Data(total: 0),
    apply: apply,
    declarations: [
      tazuna.declare_command(add()),
      tazuna.declare_own_command(audit()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [notify()],
    invariants: [
      tazuna.rule("not_negative", fn(data: Data) { data.total >= 0 }),
    ],
    deadlines: [],
    cascade_limit: 1,
  )
}

fn apply(ctx: tazuna.ApplyContext(Data), event: Event) -> Data {
  let data = ctx.data
  case event {
    Added(n) -> Data(total: data.total + n)
  }
}

fn add() -> tazuna.Command(Data, Event, Caller, Int, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [
      tazuna.rule("positive", fn(n: Int) { n > 0 }),
    ],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, Int)) {
      Ok([Added(ctx.payload)])
    },
    ensures: [
      tazuna.rule("grows", fn(after: tazuna.After(Data, Caller, Int)) {
        after.data.total > after.ctx.data.total
      }),
    ],
  )
}

fn audit() -> tazuna.OwnCommand(Data, Event, Int, tazuna.Never) {
  tazuna.own_command(
    validates: [],
    decide: fn(_ctx: tazuna.OwnCommandContext(Data, Int)) { Ok([]) },
    ensures: [],
  )
}

fn notify() -> tazuna.Reaction(Data, Event) {
  tazuna.reaction(react: fn(_ctx: tazuna.ReactionContext(Data), event: Event) {
    case event {
      Added(n) -> [
        tazuna.request_external_command(
          command: send(),
          payload: n,
          on_response: fn(_response) { [] },
        ),
        tazuna.request_command(
          command: audit(),
          payload: n,
          on_response: fn(_response) { [] },
        ),
      ]
    }
  })
}

fn send() -> tazuna.ExternalCommand(Int, Nil, tazuna.Never) {
  tazuna.external_command()
}

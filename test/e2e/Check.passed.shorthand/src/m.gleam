//// `label:` stands for whatever the name is there: a function (`apply:`), a constant (`cascade_limit:`, `step:`) or a
//// variable (`total:`, `amount:`).

import tazuna

pub type Data {
  Data(total: Int, step: Int, turns: Int)
}

pub type Event {
  Added(amount: Int)
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [])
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

const cascade_limit: Int = 1

const step: Int = 1

fn counter() -> tazuna.Service(Data) {
  tazuna.service(
    name: "counter",
    initial: Data(total: 0, step:, turns: 0),
    apply:,
    declarations: [tazuna.declare_command(add())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: invariants(),
    deadlines: [],
    cascade_limit:,
  )
}

fn apply(ctx: tazuna.ApplyContext(Data), event: Event) -> Data {
  let data = ctx.data
  case event {
    Added(amount:) -> {
      let total = data.total + amount
      Data(..data, total:, step:)
    }
  }
}

fn add() -> tazuna.Command(Data, Event, Caller, Int, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [tazuna.rule("positive", fn(n: Int) { n > 0 })],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, Int)) {
      let amount = ctx.payload
      Ok([Added(amount:)])
    },
    ensures: [
      tazuna.rule("grows", fn(after: tazuna.After(Data, Caller, Int)) {
        after.data.total > after.ctx.data.total
      }),
    ],
  )
}

fn invariants() -> List(tazuna.Rule(Data)) {
  [tazuna.rule("not_negative", fn(data: Data) { data.total >= 0 })]
}

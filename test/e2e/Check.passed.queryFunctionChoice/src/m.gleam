//// The query picks a function by a `case` in its rule and in its `resolve`, which also builds a `Bounds`. The solver has
//// no term for a function chosen by a value and none for a structure value, but prove asks it nothing of a query, whose
//// step changes no state, so every command takes the model.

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
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [])
}

pub fn model() -> tazuna.Model {
  tazuna.model(resource_limit: 50_000_000, try_limit: 100_000, scopes: [
    tazuna.scope(
      service: counter(),
      bounds: tazuna.bounds(max_items: 1, except: []),
      explore: tazuna.explore(
        advances: [],
        values: tazuna.values(ints: [2], strings: [], dates: [], outside_ids: 0),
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
      tazuna.declare_query(stepped()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [
      tazuna.rule("not_negative", fn(data: Data) { data.total >= 0 }),
    ],
    deadlines: [],
    cascade_limit: 1,
  )
}

fn apply(ctx: tazuna.ApplyContext(Data), event: Event) -> Data {
  case event {
    Added(n) -> Data(total: ctx.data.total + n)
  }
}

fn add() -> tazuna.Command(Data, Event, Caller, Nil, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(_ctx: tazuna.CommandContext(Data, Caller, Nil)) {
      Ok([Added(1)])
    },
    ensures: [],
  )
}

fn stepped() -> tazuna.Query(Data, Caller, Int, Int) {
  tazuna.query(
    callers: tazuna.outside(User, []),
    validates: [
      tazuna.rule("near_zero", fn(n: Int) {
        let size = case n < 0 {
          True -> fn(n: Int) { 0 - n }
          False -> fn(n: Int) { n }
        }
        size(n) <= 1
      }),
    ],
    resolve: fn(ctx: tazuna.QueryContext(Data, Caller, Int)) {
      let _ = tazuna.bounds(max_items: ctx.payload, except: [])
      let step = case ctx.data.total > 0 {
        True -> fn(n: Int) { n + ctx.payload }
        False -> fn(n: Int) { n }
      }
      step(ctx.data.total)
    },
  )
}

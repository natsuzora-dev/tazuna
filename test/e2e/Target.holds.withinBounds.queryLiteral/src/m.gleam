//// `decide` builds a bag of one item more than the data's, which goes past the bounds, so the verdicts assume that no
//// step does. The bag of two that the query writes changes none of them: prove asks nothing about a query called from
//// outside.

import tazuna
import tazuna/bag

pub type Data {
  Data(names: bag.Bag(String))
}

pub type Event {
  Named(name: String)
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(names())], externals: [])
}

pub fn model() -> tazuna.Model {
  tazuna.model(resource_limit: 50_000_000, try_limit: 100_000, scopes: [
    tazuna.scope(
      service: names(),
      bounds: tazuna.bounds(max_items: 1, except: []),
      explore: tazuna.explore(
        advances: [],
        values: tazuna.values(
          ints: [],
          strings: ["a"],
          dates: [],
          outside_ids: 0,
        ),
        except: [],
      ),
    ),
  ])
}

fn names() -> tazuna.Service(Data) {
  tazuna.service(
    name: "names",
    initial: Data(names: bag.from_list([])),
    apply: apply,
    declarations: [
      tazuna.declare_command(add()),
      tazuna.declare_query(count()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [
      tazuna.rule("at_most_1", fn(data: Data) { bag.size(data.names) <= 1 }),
    ],
    deadlines: [],
    cascade_limit: 1,
  )
}

fn apply(_ctx: tazuna.ApplyContext(Data), event: Event) -> Data {
  case event {
    Named(name) -> Data(names: bag.from_list([name]))
  }
}

fn add() -> tazuna.Command(Data, Event, Caller, String, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, String)) {
      case bag.size(bag.insert(ctx.data.names, ctx.payload)) > 1 {
        True -> Ok([])
        False -> Ok([Named(ctx.payload)])
      }
    },
    ensures: [],
  )
}

fn count() -> tazuna.Query(Data, Caller, Nil, Int) {
  tazuna.query(
    callers: tazuna.outside(User, []),
    validates: [],
    resolve: fn(ctx: tazuna.QueryContext(Data, Caller, Nil)) {
      bag.size(ctx.data.names) + bag.size(bag.from_list(["x", "y"]))
    },
  )
}

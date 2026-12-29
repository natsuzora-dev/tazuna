//// A query of one service and a command of the other list a caller with two roles where the scope's bound gives a list
//// one: a caller is within the bounds as every input is, so check refuses the model for each, and says which of the
//// listed callers it is. The two items `resolve` and `decide` write change nothing: the bound is the model's.

import tazuna
import tazuna/bag

pub type Data {
  Data(total: Int)
}

pub type Event {
  Set(total: Int)
}

pub type Caller {
  User(roles: List(String))
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [tazuna.any_service(reader()), tazuna.any_service(writer())],
    externals: [],
  )
}

pub fn model() -> tazuna.Model {
  tazuna.model(resource_limit: 50_000_000, try_limit: 100_000, scopes: [
    scope(reader()),
    scope(writer()),
  ])
}

fn scope(service: tazuna.Service(Data)) -> tazuna.Scope {
  tazuna.scope(
    service: service,
    bounds: tazuna.bounds(max_items: 1, except: []),
    explore: tazuna.explore(
      advances: [],
      values: tazuna.values(
        ints: [],
        strings: ["admin"],
        dates: [],
        outside_ids: 0,
      ),
      except: [],
    ),
  )
}

fn reader() -> tazuna.Service(Data) {
  tazuna.service(
    name: "reader",
    initial: Data(total: 0),
    apply: apply,
    declarations: [tazuna.declare_query(total())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade_limit: 1,
  )
}

fn writer() -> tazuna.Service(Data) {
  tazuna.service(
    name: "writer",
    initial: Data(total: 0),
    apply: apply,
    declarations: [tazuna.declare_command(count())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade_limit: 1,
  )
}

fn apply(_ctx: tazuna.ApplyContext(Data), event: Event) -> Data {
  case event {
    Set(total) -> Data(total: total)
  }
}

fn total() -> tazuna.Query(Data, Caller, Nil, Int) {
  tazuna.query(
    callers: tazuna.outside(User(["admin"]), [User(["admin", "auditor"])]),
    validates: [],
    resolve: fn(ctx: tazuna.QueryContext(Data, Caller, Nil)) {
      ctx.data.total + bag.size(bag.from_list(["x", "y"]))
    },
  )
}

fn count() -> tazuna.Command(Data, Event, Caller, Nil, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User(["admin", "auditor"]), []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, Nil)) {
      Ok([Set(ctx.data.total + bag.size(bag.from_list(["x", "y"])))])
    },
    ensures: [],
  )
}

//// The own command and the own query pick a function by a `case` and call it: the solver has no term for a function
//// chosen by a value, so check refuses the model, though no handler ever sends either.

import tazuna
import tazuna/table

pub type Data {
  Data(seen: table.Table(Int, Int))
}

pub type Event {
  Seen(value: Int)
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(watcher())], externals: [])
}

pub fn model() -> tazuna.Model {
  tazuna.model(resource_limit: 50_000_000, try_limit: 100_000, scopes: [
    tazuna.scope(
      service: watcher(),
      bounds: tazuna.bounds(max_items: 1, except: [
        tazuna.bound(of: fn(data: Data) { data.seen }, max_items: 2),
      ]),
      explore: tazuna.explore(
        advances: [],
        values: tazuna.values(ints: [0], strings: [], dates: [], outside_ids: 0),
        except: [],
      ),
    ),
  ])
}

fn watcher() -> tazuna.Service(Data) {
  tazuna.service(
    name: "watcher",
    initial: Data(seen: table.new()),
    apply: apply,
    declarations: [
      tazuna.declare_command(see()),
      tazuna.declare_own_command(recount()),
      tazuna.declare_own_query(stepped()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: invariants(),
    deadlines: [],
    cascade_limit: 1,
  )
}

fn apply(ctx: tazuna.ApplyContext(Data), event: Event) -> Data {
  let data = ctx.data
  case event {
    Seen(n) -> Data(seen: table.insert(data.seen, n, n))
  }
}

fn see() -> tazuna.Command(Data, Event, Caller, Int, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, Int)) {
      Ok([Seen(ctx.payload)])
    },
    ensures: [],
  )
}

fn recount() -> tazuna.OwnCommand(Data, Event, Int, tazuna.Never) {
  tazuna.own_command(
    validates: [],
    decide: fn(ctx: tazuna.OwnCommandContext(Data, Int)) {
      let step = case ctx.payload > 1 {
        True -> fn(n: Int) { n + 1 }
        False -> fn(n: Int) { n }
      }
      Ok([Seen(step(0))])
    },
    ensures: [],
  )
}

fn stepped() -> tazuna.OwnQuery(Data, Int, Int) {
  tazuna.own_query(
    validates: [],
    resolve: fn(ctx: tazuna.OwnQueryContext(Data, Int)) {
      let step = case ctx.payload > 1 {
        True -> fn(n: Int) { n + 1 }
        False -> fn(n: Int) { n }
      }
      step(0)
    },
  )
}

fn invariants() -> List(tazuna.Rule(Data)) {
  [tazuna.rule("not_negative", fn(data: Data) { table.size(data.seen) >= 0 })]
}

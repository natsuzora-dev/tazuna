//// The command's decide calls a function that returns `Values`: the solver has no value for the structure value its
//// body builds, so check refuses the model at the built-in in that body.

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
        values: tazuna.values(ints: [], strings: [], dates: [], outside_ids: 0),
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
    declarations: [tazuna.declare_command(see())],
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
      let values = values()
      let _ = values
      Ok([Seen(ctx.payload)])
    },
    ensures: [],
  )
}

fn invariants() -> List(tazuna.Rule(Data)) {
  [
    tazuna.rule("in_step", fn(data: Data) { table.size(data.seen) >= 0 }),
  ]
}

fn values() -> tazuna.Values {
  tazuna.values(ints: [], strings: [], dates: [], outside_ids: 0)
}

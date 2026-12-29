//// The table holds one entry, well within its own bound of nine, and the list in the entry holds two items where
//// `max_items` gives a list one: the line names the field and the bound of 1, which only `max_items` raises.

import tazuna
import tazuna/table

pub type Data {
  Data(seen: table.Table(Int, List(Int)))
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
        tazuna.bound(of: fn(data: Data) { data.seen }, max_items: 9),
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
    initial: Data(seen: table.new() |> table.insert(1, [1, 2])),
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
    Seen(n) -> Data(seen: table.insert(data.seen, n, [n]))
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

fn invariants() -> List(tazuna.Rule(Data)) {
  [
    tazuna.rule("in_step", fn(data: Data) { table.size(data.seen) >= 0 }),
  ]
}

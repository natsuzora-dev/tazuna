//// Both services have an invariant that calls a function picked by a value, and the initial data of `watcher` hold three
//// entries where the scope's bound gives the table two. One run prints what check refuses in each service, and for the one
//// past its bounds only that: the picked function of `watcher` comes out once its data are within them.

import tazuna
import tazuna/table

pub type Data {
  Data(seen: table.Table(Int, Int))
}

pub type Event {
  Seen(value: Int)
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [tazuna.any_service(watcher()), tazuna.any_service(viewer())],
    externals: [],
  )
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
    tazuna.scope(
      service: viewer(),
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
  service(
    "watcher",
    table.new()
      |> table.insert(1, 1)
      |> table.insert(2, 2)
      |> table.insert(3, 3),
    tazuna.rule("in_step", fn(data: Data) {
      let step = case table.size(data.seen) > 1 {
        True -> fn(n: Int) { n + 1 }
        False -> fn(n: Int) { n }
      }
      step(0) >= 0
    }),
  )
}

fn viewer() -> tazuna.Service(Data) {
  service(
    "viewer",
    table.new() |> table.insert(1, 1) |> table.insert(2, 2),
    tazuna.rule("in_view", fn(data: Data) {
      let step = case table.size(data.seen) > 1 {
        True -> fn(n: Int) { n + 1 }
        False -> fn(n: Int) { n }
      }
      step(0) >= 0
    }),
  )
}

fn service(
  name: String,
  seen: table.Table(Int, Int),
  invariant: tazuna.Rule(Data),
) -> tazuna.Service(Data) {
  tazuna.service(
    name: name,
    initial: Data(seen: seen),
    apply: apply,
    declarations: [],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [invariant],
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

//// The invariant calls a function picked by a value, and the initial data of both services hold three entries where
//// the scope's bound gives the table two. One run prints all that check refuses.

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
    services: [
      tazuna.any_service(service("watcher", choosing())),
      tazuna.any_service(service("viewer", [])),
    ],
    externals: [],
  )
}

pub fn model() -> tazuna.Model {
  tazuna.model(resource_limit: 50_000_000, try_limit: 100_000, scopes: [
    tazuna.scope(
      service: service("watcher", choosing()),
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
      service: service("viewer", []),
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

fn service(
  name: String,
  invariants: List(tazuna.Rule(Data)),
) -> tazuna.Service(Data) {
  tazuna.service(
    name: name,
    initial: Data(
      seen: table.new()
      |> table.insert(1, 1)
      |> table.insert(2, 2)
      |> table.insert(3, 3),
    ),
    apply: apply,
    declarations: [],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: invariants,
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

fn choosing() -> List(tazuna.Rule(Data)) {
  [
    tazuna.rule("in_step", fn(data: Data) {
      let step = case table.size(data.seen) > 1 {
        True -> fn(n: Int) { n + 1 }
        False -> fn(n: Int) { n }
      }
      step(0) >= 0
    }),
  ]
}

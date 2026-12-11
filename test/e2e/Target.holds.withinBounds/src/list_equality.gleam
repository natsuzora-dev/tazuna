//// The invariant compares two lists of tables by Gleam's `==`, which a step's question asks position by position,
//// each table as a table.

import tazuna
import tazuna/table

pub type Data {
  Data(seen: table.Table(Int, Int), last: table.Table(Int, Int))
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
  tazuna.model(
    resource_limit: 50_000_000,
    try_limit: 100_000,
    budgets: tazuna.budgets(
      questions: tazuna.no_limit(),
      states: tazuna.no_limit(),
      transitions: tazuna.no_limit(),
    ),
    scopes: [
      tazuna.scope(
        service: watcher(),
        bounds: tazuna.bounds(max_items: 1, except: [
          tazuna.bound(
            of: tazuna.table_field(fn(data: Data) { data.seen }),
            max_items: 2,
          ),
          tazuna.bound(
            of: tazuna.table_field(fn(data: Data) { data.last }),
            max_items: 2,
          ),
        ]),
        explore: tazuna.explore(
          max_depth: 0,
          max_states: 1,
          items_at_most: 1,
          advances: [],
          values: [
            tazuna.values(
              of: tazuna.command_input(see()),
              ints: [1],
              strings: [],
              dates: [],
              outside_ids: 0,
            ),
          ],
        ),
        search: tazuna.search(max_steps: 5),
      ),
    ],
  )
}

fn watcher() -> tazuna.Service(Data) {
  tazuna.service(
    name: "watcher",
    initial: Data(seen: table.new(), last: table.new()),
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
    Seen(n) ->
      Data(
        seen: table.insert(data.seen, n, n),
        last: table.insert(data.last, n, n),
      )
  }
}

fn see() -> tazuna.Command(
  Data,
  Event,
  Caller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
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
    tazuna.rule("in_step", fn(data: Data) { [data.seen] == [data.last] }),
  ]
}

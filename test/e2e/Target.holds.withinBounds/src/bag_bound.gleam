//// `see` puts a number in the bag `seen`, which the model bounds apart from the other collections with `bag_field`:
//// the line names that bound under `except`.

import tazuna.{type CommandContext}
import tazuna/bag.{type Bag}

pub type Records {
  Records(seen: Bag(Int), tags: Bag(Int))
}

pub type Event {
  Saw(n: Int)
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(seen())], externals: [])
}

pub fn model() -> tazuna.Model {
  tazuna.model(
    resource_limit: 50_000_000,
    tries: 100_000,
    budgets: tazuna.budgets(
      questions: tazuna.no_limit(),
      states: tazuna.no_limit(),
      transitions: tazuna.no_limit(),
    ),
    scopes: [
      tazuna.scope(
        service: seen(),
        bounds: tazuna.bounds(at_most: 1, except: [
          tazuna.bound(
            of: tazuna.bag_field(fn(records: Records) { records.seen }),
            at_most: 2,
          ),
        ]),
        explore: tazuna.explore(
          depth: 0,
          states: 1,
          items_at_most: 1,
          waits: [],
          values: [],
        ),
        search: tazuna.search(steps: 1),
      ),
    ],
  )
}

fn seen() -> tazuna.Service(Records) {
  tazuna.service(
    name: "seen",
    initial: Records(seen: bag.from_list([]), tags: bag.from_list([])),
    apply: apply,
    declarations: [tazuna.declare_command(see())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [
      tazuna.rule("positive", fn(records: Records) {
        bag.all(records.seen, satisfying: fn(n) { n > 0 })
      }),
    ],
    deadlines: [],
    cascade: 1,
    scenarios: [],
  )
}

fn apply(ctx: tazuna.ApplyContext(Records), event: Event) -> Records {
  case event {
    Saw(n) -> Records(..ctx.records, seen: bag.insert(ctx.records.seen, n))
  }
}

fn see() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "see",
    callers: tazuna.outside(User, []),
    accepts: [tazuna.rule("positive", fn(n: Int) { n > 0 })],
    decide: fn(ctx: CommandContext(Records, Caller, Int)) {
      Ok([Saw(ctx.input)])
    },
    ensures: [],
  )
}

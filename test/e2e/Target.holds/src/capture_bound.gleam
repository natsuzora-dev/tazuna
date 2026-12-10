import tazuna.{type CommandContext}
import tazuna/bag.{type Bag}

/// A captured bag of five gives `Bag(Int)` five slots; the records' bag is still checked within its bound of 1.
pub type Records {
  Records(seen: Bag(Int))
}

pub type Event {
  Dropped(value: Int)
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
        bounds: tazuna.bounds(at_most: 1, except: []),
        explore: tazuna.explore(
          depth: 0,
          states: 1,
          items_at_most: 1,
          waits: [],
          values: [
            tazuna.values(
              of: tazuna.command_input(drop()),
              ints: [1],
              strings: [],
              dates: [],
              outside_ids: 0,
            ),
          ],
        ),
        search: tazuna.search(steps: 3),
      ),
    ],
  )
}

fn seen() -> tazuna.Service(Records) {
  let allowed = bag.from_list([0, 1, 2, 3, 4])
  tazuna.service(
    name: "seen",
    initial: Records(seen: bag.from_list([])),
    apply: apply,
    declarations: [tazuna.declare_command(drop())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [
      tazuna.rule("never three", fn(records: Records) {
        bag.size(records.seen) != 3 && bag.size(allowed) == 5
      }),
    ],
    deadlines: [],
    cascade: 1,
    scenarios: [],
  )
}

fn apply(ctx: tazuna.ApplyContext(Records), event: Event) -> Records {
  case event {
    Dropped(n) ->
      Records(seen: bag.filter(ctx.records.seen, keeping: fn(x) { x != n }))
  }
}

fn drop() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "drop",
    callers: tazuna.outside(User, []),
    accepts: [],
    decide: fn(ctx: CommandContext(Records, Caller, Int)) {
      Ok([Dropped(ctx.input)])
    },
    ensures: [],
  )
}

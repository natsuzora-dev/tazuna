//// The initial records hold two tags, past the bounds' `at_most` 1, though the bound of 3 on `others` gives the bag
//// type slots for them. No state prove and explore speak of is one a run starts from, so check refuses the model.

import tazuna.{type CommandContext}
import tazuna/bag.{type Bag}

pub type Records {
  Records(tags: Bag(String), others: Bag(String))
}

pub type Event {
  Tagged(name: String)
  Crowded
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(seeded())], externals: [])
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
        service: seeded(),
        bounds: tazuna.bounds(at_most: 1, except: [
          tazuna.bound(
            of: tazuna.bag_field(fn(records: Records) { records.others }),
            at_most: 3,
          ),
        ]),
        explore: tazuna.explore(
          depth: 3,
          states: 100,
          items_at_most: 1,
          waits: [],
          values: [
            tazuna.values(
              of: tazuna.command_input(tag()),
              ints: [],
              strings: ["a"],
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

fn seeded() -> tazuna.Service(Records) {
  tazuna.service(
    name: "seeded",
    initial: Records(tags: bag.from_list(["x", "y"]), others: bag.from_list([])),
    apply: apply,
    declarations: [tazuna.declare_command(tag())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade: 1,
    scenarios: [],
  )
}

fn apply(ctx: tazuna.ApplyContext(Records), event: Event) -> Records {
  let records = ctx.records
  case event {
    Tagged(t) -> Records(..records, tags: bag.insert(records.tags, t))
    Crowded -> records
  }
}

fn tag() -> tazuna.Command(
  Records,
  Event,
  Caller,
  String,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "tag",
    callers: tazuna.outside(User, []),
    accepts: [],
    decide: fn(ctx: CommandContext(Records, Caller, String)) {
      case bag.size(ctx.records.tags) >= 2 {
        True -> Ok([Crowded])
        False -> Ok([Tagged(ctx.input)])
      }
    },
    ensures: [],
  )
}

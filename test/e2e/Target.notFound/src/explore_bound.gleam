//// A third tag needs two tags held, past the bounds' `at_most` 1, so `Crowded` is unreachable within the bounds.
//// explore checks the step that adds the second tag but keeps no state past the bound, so it does not reach
//// `Crowded` either.

import tazuna.{type CommandContext}
import tazuna/bag.{type Bag}

pub type Records {
  Records(tags: Bag(String))
}

pub type Event {
  Tagged(name: String)
  Crowded
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(tags())], externals: [])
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
        service: tags(),
        bounds: tazuna.bounds(at_most: 1, except: []),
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

fn tags() -> tazuna.Service(Records) {
  tazuna.service(
    name: "tags",
    initial: Records(tags: bag.from_list([])),
    apply: apply,
    declarations: [tazuna.declare_command(tag())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [],
    responses: [],
    cascade: 1,
    scenarios: [],
  )
}

fn apply(ctx: tazuna.ApplyContext(Records), event: Event) -> Records {
  let records = ctx.records
  case event {
    Tagged(t) -> Records(tags: bag.insert(records.tags, t))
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

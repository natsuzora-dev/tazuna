//// The initial records hold two tags, past the bounds' `at_most` 1, so no state is within the bounds and
//// `Crowded`, which the first tag step from the initial state reaches, is unreachable within them. explore keeps no
//// state past the bounds, the initial one included, as prove speaks of none, so it tries no run and judges no target.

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
  tazuna.spec(services: [tazuna.any_service(seeded())], externals: [])
}

pub fn model() -> tazuna.Model {
  tazuna.model(resource_limit: 50_000_000, budgets: [], scopes: [
    tazuna.scope(
      service: seeded(),
      bounds: tazuna.bounds(at_most: 1, except: []),
      explore: tazuna.explore(
        depth: 3,
        states: 100,
        items_at_most: 1,
        waits: [],
        values: [
          tazuna.values(of: tazuna.command_input(tag()), try: [
            tazuna.strings(["a"]),
          ]),
        ],
      ),
      search: tazuna.search(steps: 3),
    ),
  ])
}

fn seeded() -> tazuna.Service(Records) {
  tazuna.service(
    name: "seeded",
    initial: Records(tags: bag.from_list(["x", "y"])),
    apply: apply,
    declarations: [tazuna.declare_command(tag())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: fn(_records) { [] },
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
    callers: tazuna.outside([User]),
    accepts: fn(_t) { [] },
    decide: fn(ctx: CommandContext(Records, Caller, String)) {
      case bag.size(ctx.records.tags) >= 2 {
        True -> Ok([Crowded])
        False -> Ok([Tagged(ctx.input)])
      }
    },
    ensures: fn(_ctx, _records) { [] },
  )
}

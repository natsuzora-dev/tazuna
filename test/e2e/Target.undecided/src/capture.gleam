import tazuna.{type CommandContext}
import tazuna/bag

pub type Records {
  Records(count: Int)
}

pub type Event {
  Seen(value: Int)
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(lister())], externals: [])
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
        service: lister(),
        bounds: tazuna.bounds(at_most: 1, except: []),
        explore: tazuna.explore(
          depth: 0,
          states: 1,
          items_at_most: 1,
          waits: [],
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
        search: tazuna.search(steps: 5),
      ),
    ],
  )
}

fn lister() -> tazuna.Service(Records) {
  let allowed = bag.from_list([0, 1, 2, 3, 4])
  tazuna.service(
    name: "lister",
    initial: Records(count: 0),
    apply: apply,
    declarations: [tazuna.declare_command(see())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [
      tazuna.rule("listed", fn(records: Records) {
        bag.contains(allowed, records.count) || records.count >= 5
      }),
    ],
    deadlines: [],
    cascade: 1,
    scenarios: [],
  )
}

fn apply(ctx: tazuna.ApplyContext(Records), event: Event) -> Records {
  case event {
    Seen(n) -> Records(count: ctx.records.count + n)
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
    accepts: [],
    decide: fn(ctx: CommandContext(Records, Caller, Int)) {
      Ok([Seen(ctx.input)])
    },
    ensures: [],
  )
}

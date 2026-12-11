import tazuna.{type CommandContext}
import tazuna/bag.{type Bag}

pub type Records {
  Records(total: Int, log: Bag(Int))
}

pub type Event {
  Added(amount: Int)
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [])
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
        service: counter(),
        bounds: tazuna.bounds(at_most: 0, except: []),
        explore: tazuna.explore(
          depth: 2,
          states: 100,
          items_at_most: 1,
          waits: [],
          values: [
            tazuna.values(
              of: tazuna.command_input(add()),
              ints: [1],
              strings: [],
              dates: [],
              outside_ids: 0,
            ),
          ],
        ),
        search: tazuna.search(steps: 1),
      ),
    ],
  )
}

fn counter() -> tazuna.Service(Records) {
  tazuna.service(
    name: "counter",
    initial: Records(total: 0, log: bag.from_list([])),
    apply: fn(ctx: tazuna.ApplyContext(Records), event: Event) {
      let Added(n) = event
      Records(total: ctx.records.total + n, log: bag.insert(ctx.records.log, n))
    },
    declarations: [tazuna.declare_command(add())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [
      tazuna.rule("not negative", fn(records: Records) { records.total >= 0 }),
    ],
    deadlines: [],
    cascade: 3,
  )
}

fn add() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Int,
  tazuna.Never,
  tazuna.Sendable,
) {
  tazuna.command(
    name: "add",
    callers: tazuna.outside_and_own(User, []),
    accepts: [tazuna.rule("positive", fn(n: Int) { n > 0 })],
    decide: fn(ctx: CommandContext(Records, Caller, Int)) {
      Ok([Added(ctx.input)])
    },
    ensures: [],
  )
}

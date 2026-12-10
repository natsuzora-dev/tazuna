import tazuna.{type CommandContext}

pub type Records {
  Records(total: Int)
}

pub type Event {
  Added(amount: Int)
}

pub type Caller {
  User
}

pub type TooBig {
  TooBig
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(outside())], externals: [])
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
        service: outside(),
        bounds: tazuna.bounds(at_most: 1, except: []),
        explore: tazuna.explore(
          depth: 1,
          states: 10,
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
            tazuna.values(
              of: tazuna.command_input(drop()),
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

/// Named so that its traces go to written/outside, a symbolic link out of
/// written/ in this case.
fn outside() -> tazuna.Service(Records) {
  tazuna.service(
    name: "outside",
    initial: Records(total: 0),
    apply: fn(ctx: tazuna.ApplyContext(Records), event: Event) {
      let Added(n) = event
      Records(total: ctx.records.total + n)
    },
    declarations: [
      tazuna.declare_command(add()),
      tazuna.declare_command(drop()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade: 1,
    scenarios: [],
  )
}

fn add() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Int,
  TooBig,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "add",
    callers: tazuna.outside(User, []),
    accepts: [],
    decide: fn(ctx: CommandContext(Records, Caller, Int)) {
      case ctx.input > 1000 {
        True -> Error(TooBig)
        False -> Ok([Added(ctx.input)])
      }
    },
    ensures: [],
  )
}

fn drop() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Int,
  TooBig,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "drop",
    callers: tazuna.outside(User, []),
    accepts: [],
    decide: fn(_ctx: CommandContext(Records, Caller, Int)) { Error(TooBig) },
    ensures: [],
  )
}

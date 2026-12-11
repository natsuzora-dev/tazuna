import gleam/option
import tazuna

pub type Data {
  Data(total: Int)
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
    try_limit: 100_000,
    budgets: tazuna.budgets(
      questions: option.None,
      states: option.None,
      steps_run: option.None,
    ),
    scopes: [
      tazuna.scope(
        service: outside(),
        bounds: tazuna.bounds(max_items: 1, except: []),
        explore: tazuna.explore(
          max_depth: 1,
          max_states: 10,
          items_at_most: 1,
          advances: [],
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
        search: tazuna.search(max_steps: 1),
      ),
    ],
  )
}

/// Named so that its traces go to written/outside, a symbolic link out of
/// written/ in this case.
fn outside() -> tazuna.Service(Data) {
  tazuna.service(
    name: "outside",
    initial: Data(total: 0),
    apply: fn(ctx: tazuna.ApplyContext(Data), event: Event) {
      let Added(n) = event
      Data(total: ctx.data.total + n)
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
    cascade_limit: 1,
  )
}

fn add() -> tazuna.Command(Data, Event, Caller, Int, TooBig, tazuna.OutsideOnly) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, Int)) {
      case ctx.payload > 1000 {
        True -> Error(TooBig)
        False -> Ok([Added(ctx.payload)])
      }
    },
    ensures: [],
  )
}

fn drop() -> tazuna.Command(
  Data,
  Event,
  Caller,
  Int,
  TooBig,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(_ctx: tazuna.CommandContext(Data, Caller, Int)) { Error(TooBig) },
    ensures: [],
  )
}

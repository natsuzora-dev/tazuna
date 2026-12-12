import gleam/option
import tazuna

pub type Data {
  Data(last: option.Option(tazuna.Id))
}

pub type Event {
  Opened(id: tazuna.Id)
}

pub type Caller {
  User
}

pub type Refused {
  Refused(id: tazuna.Id)
}

fn apply(_ctx: tazuna.ApplyContext(Data), e: Event) -> Data {
  case e {
    Opened(id) -> Data(last: option.Some(id))
  }
}

fn open() -> tazuna.Command(Data, Event, Caller, Int, Refused) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(c: tazuna.CommandContext(Data, Caller, Int)) {
      let id = tazuna.fresh(c.fresh, "ticket")
      case c.payload > 5 {
        True -> Error(Refused(id))
        False -> Ok([Opened(id)])
      }
    },
    ensures: [],
  )
}

fn desk() -> tazuna.Service(Data) {
  tazuna.service(
    name: "desk",
    initial: Data(last: option.None),
    apply: apply,
    declarations: [tazuna.declare_command(open())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade_limit: 1,
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(desk())], externals: [])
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
        service: desk(),
        bounds: tazuna.bounds(max_items: 1, except: []),
        explore: tazuna.explore(
          max_depth: 2,
          max_states: 100,
          advances: [],
          values: tazuna.values(
            ints: [1, 9],
            strings: [],
            dates: [],
            outside_ids: 0,
          ),
          except: [],
        ),
        search: tazuna.search(max_steps: 3),
      ),
    ],
  )
}

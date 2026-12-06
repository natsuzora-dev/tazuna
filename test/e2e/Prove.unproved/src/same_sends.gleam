//// `on_went` and `on_gone` write the same send, so their kinds share one name and one commute target. `go` decides
//// two `Went`s and no `Gone`, so `on_went`'s two sets wait together and do not commute, while `on_gone`'s kind never
//// waits. The target reads unproved whichever place comes first; here `on_gone`'s kind sorts first, by its name.

import tazuna.{type CommandContext}

pub type Records {
  Records(last: Int)
}

pub type Event {
  Went(n: Int)
  Gone(n: Int)
  Set(n: Int)
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(sets())], externals: [])
}

pub fn model() -> tazuna.Model {
  tazuna.model(resource_limit: 50_000_000, budgets: [], scopes: [
    tazuna.scope(
      service: sets(),
      bounds: tazuna.bounds(at_most: 1, except: []),
      explore: tazuna.explore(
        depth: 0,
        states: 1,
        items_at_most: 1,
        waits: [],
        values: [],
      ),
      search: tazuna.search(steps: 2),
    ),
  ])
}

fn sets() -> tazuna.Service(Records) {
  tazuna.service(
    name: "unsent_first",
    initial: Records(last: 0),
    apply: apply,
    declarations: [tazuna.declare_command(go()), tazuna.declare_command(set())],
    subscriptions: [],
    machines: [],
    reactions: [on_went(), on_gone()],
    invariants: fn(_records: Records) { [] },
    responses: [],
    cascade: 2,
    scenarios: [],
  )
}

fn apply(_ctx: tazuna.ApplyContext(Records), event: Event) -> Records {
  case event {
    Set(n) -> Records(last: n)
    _ -> Records(last: 0)
  }
}

fn go() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Nil,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "go",
    callers: tazuna.outside([User]),
    accepts: fn(_n: Nil) { [] },
    decide: fn(_ctx: CommandContext(Records, Caller, Nil)) {
      Ok([Went(1), Went(2)])
    },
    ensures: fn(_ctx: CommandContext(Records, Caller, Nil), _records: Records) {
      []
    },
  )
}

fn set() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Int,
  tazuna.Never,
  tazuna.Sendable,
) {
  tazuna.command(
    name: "set",
    callers: tazuna.own(),
    accepts: fn(_n: Int) { [] },
    decide: fn(ctx: CommandContext(Records, Caller, Int)) {
      Ok([Set(ctx.input)])
    },
    ensures: fn(_ctx: CommandContext(Records, Caller, Int), _records: Records) {
      []
    },
  )
}

fn on_went() -> tazuna.Reaction(Records, Event) {
  tazuna.reaction(
    name: "on_went",
    react: fn(_ctx: tazuna.ReactionContext(Records), event: Event) {
      case event {
        Went(n) -> [
          tazuna.send_command(command: set(), input: n, on_answer: fn(_answer) {
            []
          }),
        ]
        _ -> []
      }
    },
  )
}

fn on_gone() -> tazuna.Reaction(Records, Event) {
  tazuna.reaction(
    name: "on_gone",
    react: fn(_ctx: tazuna.ReactionContext(Records), event: Event) {
      case event {
        Gone(n) -> [
          tazuna.send_command(command: set(), input: n, on_answer: fn(_answer) {
            []
          }),
        ]
        _ -> []
      }
    },
  )
}

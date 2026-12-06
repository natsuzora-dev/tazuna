//// `go` queues two sets of different values, and a set keeps its value only where the records hold two or more
//// numbers, so the two orders end differently only from a state past the bounds' `at_most`. The captured bag of five
//// gives `Bag(Int)` five slots; the commute target is still checked from states within the bound of 1.

import tazuna.{type CommandContext}
import tazuna/bag.{type Bag}

pub type Records {
  Records(seen: Bag(Int), last: Int)
}

pub type Event {
  Went(n: Int)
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
  let allowed = bag.from_list([0, 1, 2, 3, 4])
  tazuna.service(
    name: "sets",
    initial: Records(seen: bag.from_list([]), last: 0),
    apply: apply,
    declarations: [tazuna.declare_command(go()), tazuna.declare_command(set())],
    subscriptions: [],
    machines: [],
    reactions: [on_went()],
    invariants: fn(_records: Records) {
      [#("five allowed", bag.size(allowed) == 5)]
    },
    responses: [],
    cascade: 2,
    scenarios: [],
  )
}

fn apply(ctx: tazuna.ApplyContext(Records), event: Event) -> Records {
  case event {
    Set(n) ->
      case bag.size(ctx.records.seen) >= 2 {
        True -> Records(seen: ctx.records.seen, last: n)
        False -> ctx.records
      }
    Went(_) -> ctx.records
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

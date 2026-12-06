//// `go` queues two tags, and each tag's event carries a bag of its number once or, after the other tag turned `flip`,
//// twice. The two orders apply bags of other items, so they do not commute.

import tazuna.{type CommandContext}
import tazuna/bag.{type Bag}

pub type Records {
  Records(flip: Bool)
}

pub type Event {
  Went(n: Int)
  Tagged(items: Bag(Int))
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(tags())], externals: [])
}

pub fn model() -> tazuna.Model {
  tazuna.model(resource_limit: 50_000_000, budgets: [], scopes: [
    tazuna.scope(
      service: tags(),
      bounds: tazuna.bounds(at_most: 2, except: []),
      explore: tazuna.explore(
        depth: 0,
        states: 1,
        items_at_most: 2,
        waits: [],
        values: [],
      ),
      search: tazuna.search(steps: 2),
    ),
  ])
}

fn tags() -> tazuna.Service(Records) {
  tazuna.service(
    name: "tags",
    initial: Records(flip: False),
    apply: apply,
    declarations: [tazuna.declare_command(go()), tazuna.declare_command(tag())],
    subscriptions: [],
    machines: [],
    reactions: [on_went()],
    invariants: fn(_records: Records) { [] },
    responses: [],
    cascade: 2,
    scenarios: [],
  )
}

fn apply(ctx: tazuna.ApplyContext(Records), event: Event) -> Records {
  case event {
    Tagged(_) -> Records(flip: !ctx.records.flip)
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

fn tag() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Int,
  tazuna.Never,
  tazuna.Sendable,
) {
  tazuna.command(
    name: "tag",
    callers: tazuna.own(),
    accepts: fn(_n: Int) { [] },
    decide: fn(ctx: CommandContext(Records, Caller, Int)) {
      case ctx.records.flip {
        False -> Ok([Tagged(bag.from_list([ctx.input]))])
        True -> Ok([Tagged(bag.from_list([ctx.input, ctx.input]))])
      }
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
          tazuna.send_command(command: tag(), input: n, on_answer: fn(_answer) {
            []
          }),
        ]
        _ -> []
      }
    },
  )
}

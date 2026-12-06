//// `go` queues two tags. Each tag's event carries a list of its number, and each tag turns `flip` and keeps a list
//// of flags in the records. Both orders apply the same lists and keep equal records, so they commute: the commute
//// question compares lists by value.

import tazuna.{type CommandContext}

pub type Records {
  Records(flip: Bool, last: List(Bool))
}

pub type Event {
  Went(n: Int)
  Tagged(items: List(Int))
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
    name: "lists",
    initial: Records(flip: False, last: []),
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
    Tagged(_) ->
      Records(flip: !ctx.records.flip, last: [
        ctx.records.flip,
        !ctx.records.flip,
      ])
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
      Ok([Tagged([ctx.input])])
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

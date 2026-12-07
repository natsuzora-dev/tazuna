//// Own commands run first in, first out, in the order the spec writes them: `start` makes `zeta` send `note(1)` and
//// then `alpha` send `note(2)`, as `reactions` lists zeta first; `Noted(1)` makes `zeta` send `note(3)`, which waits
//// behind `note(2)`.

import tazuna.{type CommandContext}

pub type Records {
  Records(last: Int)
}

pub type Event {
  Started
  Noted(n: Int)
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(orderly())], externals: [])
}

fn orderly() -> tazuna.Service(Records) {
  tazuna.service(
    name: "orderly",
    initial: Records(last: 0),
    apply: apply,
    declarations: [
      tazuna.declare_command(start()),
      tazuna.declare_command(note()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [zeta(), alpha()],
    invariants: fn(_records: Records) { [] },
    responses: [],
    cascade: 3,
    scenarios: [starting()],
  )
}

fn apply(ctx: tazuna.ApplyContext(Records), event: Event) -> Records {
  case event {
    Started -> ctx.records
    Noted(n) -> Records(last: n)
  }
}

fn start() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Nil,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "start",
    callers: tazuna.outside(User, []),
    accepts: fn(_input: Nil) { [] },
    decide: fn(_ctx: CommandContext(Records, Caller, Nil)) { Ok([Started]) },
    ensures: fn(_ctx: CommandContext(Records, Caller, Nil), _records: Records) {
      []
    },
  )
}

fn note() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Int,
  tazuna.Never,
  tazuna.Sendable,
) {
  tazuna.command(
    name: "note",
    callers: tazuna.own(),
    accepts: fn(_input: Int) { [] },
    decide: fn(ctx: CommandContext(Records, Caller, Int)) {
      Ok([Noted(ctx.input)])
    },
    ensures: fn(_ctx: CommandContext(Records, Caller, Int), _records: Records) {
      []
    },
  )
}

fn send_note(n: Int) -> tazuna.Effect(Event) {
  tazuna.send_command(command: note(), input: n, on_answer: fn(_answer) { [] })
}

fn zeta() -> tazuna.Reaction(Records, Event) {
  tazuna.reaction(
    name: "zeta",
    react: fn(_ctx: tazuna.ReactionContext(Records), event: Event) {
      case event {
        Started -> [send_note(1)]
        Noted(1) -> [send_note(3)]
        Noted(_) -> []
      }
    },
  )
}

fn alpha() -> tazuna.Reaction(Records, Event) {
  tazuna.reaction(
    name: "alpha",
    react: fn(_ctx: tazuna.ReactionContext(Records), event: Event) {
      case event {
        Started -> [send_note(2)]
        Noted(_) -> []
      }
    },
  )
}

fn starting() -> tazuna.Scenario(Records, Event, Caller) {
  tazuna.scenario(name: "starting", steps: [
    tazuna.step_command(command: start(), caller: User, input: Nil),
  ])
}

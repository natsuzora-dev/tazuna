//// A reaction sends a command whose callers lack Own, through a helper that
//// takes the command as a value, so no reading of the source could pin it.

import tazuna

pub type Records {
  Records(count: Int)
}

pub type Event {
  Bumped
}

fn bump() -> tazuna.Command(Records, Event, Nil, Nil, Nil, tazuna.OutsideOnly) {
  tazuna.command(
    name: "bump",
    callers: tazuna.outside(Nil, []),
    accepts: fn(_n) { [] },
    decide: fn(_ctx) { Ok([Bumped]) },
    ensures: fn(_ctx, _r) { [] },
  )
}

fn send(
  command: tazuna.Command(Records, Event, Nil, Nil, Nil, reach),
) -> tazuna.Effect(Event) {
  // mismatch
  tazuna.send_command(command:, input: Nil, on_answer: fn(_a) { [] })
}

pub fn again() -> tazuna.Reaction(Records, Event) {
  tazuna.reaction(name: "again", react: fn(_ctx, _e) { [send(bump())] })
}

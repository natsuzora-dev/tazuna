//// A reaction sends a command whose callers lack Own, through a helper that
//// takes the command as a value, so no reading of the source could pin it.

import tazuna

pub type Data {
  Data(count: Int)
}

pub type Event {
  Bumped
}

fn bump() -> tazuna.Command(Data, Event, Nil, Nil, Nil, tazuna.OutsideOnly) {
  tazuna.command(
    callers: tazuna.outside(Nil, []),
    validates: [],
    decide: fn(_ctx) { Ok([Bumped]) },
    ensures: [],
  )
}

fn send(
  command: tazuna.Command(Data, Event, Nil, Nil, Nil, own),
) -> tazuna.Request(Event) {
  // mismatch
  tazuna.request_command(command:, payload: Nil, on_response: fn(_a) { [] })
}

pub fn again() -> tazuna.Reaction(Data, Event) {
  tazuna.reaction(name: "again", react: fn(_ctx, _e) { [send(bump())] })
}

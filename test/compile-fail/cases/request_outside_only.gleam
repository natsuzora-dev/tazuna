//// A reaction sends a command from outside, through a helper that takes the
//// command as a value, so no reading of the source could pin it:
//// `request_command` takes only an own command.

import tazuna

pub type Data {
  Data(count: Int)
}

pub type Event {
  Bumped
}

fn bump() -> tazuna.Command(Data, Event, Nil, Nil, Nil) {
  tazuna.command(
    callers: tazuna.outside(Nil, []),
    validates: [],
    decide: fn(_ctx) { Ok([Bumped]) },
    ensures: [],
  )
}

fn send(
  command: tazuna.Command(Data, Event, Nil, Nil, Nil),
) -> tazuna.Request(Event) {
  // mismatch
  tazuna.request_command(command:, payload: Nil, on_response: fn(_a) { [] })
}

pub fn again() -> tazuna.Reaction(Data, Event) {
  tazuna.reaction(react: fn(_ctx, _e) { [send(bump())] })
}

//// A command whose callers name no outside caller, written as a list of
//// callers was before: `outside` takes a first caller, so none cannot be
//// written.

import tazuna

pub type Data {
  Data(count: Int)
}

pub type Event {
  Bumped
}

pub type Caller {
  User
}

pub fn bump() -> tazuna.Command(
  Data,
  Event,
  Caller,
  Nil,
  Nil,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: callers(),
    validates: [],
    decide: fn(_ctx) { Ok([Bumped]) },
    ensures: [],
  )
}

fn callers() -> tazuna.Callers(Caller, tazuna.OutsideOnly) {
  // mismatch
  tazuna.outside([], [])
}

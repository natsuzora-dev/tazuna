//// A command whose callers name no outside caller, written as a list of
//// callers was before: `outside` takes a first caller, so none cannot be
//// written.

import tazuna

pub type Records {
  Records(count: Int)
}

pub type Event {
  Bumped
}

pub type Caller {
  User
}

pub fn bump() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Nil,
  Nil,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "bump",
    callers: callers(),
    accepts: [],
    decide: fn(_ctx) { Ok([Bumped]) },
    ensures: [],
  )
}

fn callers() -> tazuna.Callers(Caller, tazuna.OutsideOnly) {
  // mismatch
  tazuna.outside([], [])
}

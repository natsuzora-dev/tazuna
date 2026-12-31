//// What the branches tell.

import tazuna.{type Id, type Topic}

pub type Sign {
  Open
  Closed
}

pub type SignTurned {
  /// `number` goes up with each turn of a branch.
  SignTurned(branch: Id, to: Sign, number: Int)
}

pub fn signs() -> Topic(SignTurned) {
  tazuna.topic()
}

//// Two ids are equal or not, and none is the first.

import tazuna.{type Id}

pub fn is_older(one: Id, other: Id) -> Bool {
  // mismatch
  one < other
}

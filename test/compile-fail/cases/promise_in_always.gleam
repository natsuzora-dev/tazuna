//// A rule about a message stands where a rule about the data has to.

import tazuna.{type OwnPast, type Past, type Rule}
import tazuna/instant.{type Instant}

fn is_positive() -> Rule(fn(Int, Instant, Past) -> Bool) {
  tazuna.rule(fn(amount, _sent_at, _past) { amount > 0 })
}

pub fn always() -> List(Rule(fn(Int, OwnPast(Nil)) -> Bool)) {
  // mismatch
  [is_positive()]
}

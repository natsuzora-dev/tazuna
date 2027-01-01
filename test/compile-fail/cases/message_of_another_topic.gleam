//// A message goes out on a topic that holds others.

import tazuna.{type Output, type Topic}
import tazuna/bag

fn names() -> Topic(String) {
  tazuna.topic()
}

pub fn tell() -> Output(Int, Int) {
  tazuna.send(
    to: names(),
    // mismatch
    messages: fn(event: Int) { bag.from_list([event]) },
    promises: [],
  )
}

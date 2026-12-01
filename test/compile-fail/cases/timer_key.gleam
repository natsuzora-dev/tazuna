//// A scenario fires the timer of a machine whose key is an Int with a String key.

import gleam/option.{None}
import tazuna
import tazuna/bag

pub type Records {
  Records(open: List(Int))
}

pub type Event {
  Opened(key: Int)
}

pub type Phase {
  Idle
}

fn watch() -> tazuna.Machine(Records, Event, Int, Phase) {
  tazuna.machine(
    name: "watch",
    instances: fn(r: Records) { bag.from_list(r.open) },
    initial: Idle,
    on: fn(_c, _e) { tazuna.Stay },
    timers: tazuna.no_timers(),
    effect: fn(_c) { None },
    invariants: fn(_c) { [] },
  )
}

pub fn step() -> tazuna.Step(Records, Event, Nil) {
  // mismatch
  tazuna.step_timer(machine: watch(), key: "watch 1")
}

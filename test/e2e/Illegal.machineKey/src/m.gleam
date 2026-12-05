import gleam/option.{None}
import tazuna
import tazuna/bag

pub type Records {
  Records(open: List(List(Int)))
}

pub type Event {
  Opened(at: List(List(Int)))
}

pub type Phase {
  Idle
}

fn apply(_ctx: tazuna.ApplyContext(Records), e: Event) -> Records {
  case e {
    Opened(at) -> Records(open: at)
  }
}

fn watch() -> tazuna.Machine(Records, Event, List(Int), Phase) {
  tazuna.machine(
    name: "watch",
    instances: fn(r: Records) { bag.from_list(r.open) },
    initial: Idle,
    on: fn(_c: tazuna.MachineContext(Records, List(Int), Phase), _e: Event) {
      tazuna.Stay
    },
    timers: tazuna.no_timers(),
    effect: fn(_c: tazuna.MachineContext(Records, List(Int), Phase)) { [] },
    invariants: fn(_c: tazuna.MachineContext(Records, List(Int), Phase)) { [] },
  )
}

fn cells(name: String) -> tazuna.Service(Records) {
  tazuna.service(
    name: name,
    initial: Records(open: []),
    apply: apply,
    declarations: [],
    subscriptions: [],
    machines: [tazuna.any_machine(watch())],
    reactions: [],
    invariants: fn(_r) { [] },
    responses: [],
    cascade: 10,
    scenarios: [],
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(cells("cells"))], externals: [])
}

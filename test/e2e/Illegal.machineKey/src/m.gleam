import gleam/option
import tazuna
import tazuna/bag

pub type Data {
  Data(open: List(List(Int)))
}

pub type Event {
  Opened(at: List(List(Int)))
}

pub type Phase {
  Idle
}

fn apply(_ctx: tazuna.ApplyContext(Data), e: Event) -> Data {
  case e {
    Opened(at) -> Data(open: at)
  }
}

fn watch() -> tazuna.Machine(Data, Event, List(Int), Phase) {
  tazuna.machine(
    name: "watch",
    instances: fn(r: Data) { bag.from_list(r.open) },
    initial: Idle,
    on: fn(_c: tazuna.MachineContext(Data, List(Int), Phase), _e: Event) {
      tazuna.Stay
    },
    timers: tazuna.no_timers(),
    entry: fn(_c: tazuna.MachineContext(Data, List(Int), Phase)) { [] },
    invariants: [],
  )
}

fn cells(name: String) -> tazuna.Service(Data) {
  tazuna.service(
    name: name,
    initial: Data(open: []),
    apply: apply,
    declarations: [],
    subscriptions: [],
    machines: [tazuna.any_machine(watch())],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade_limit: 10,
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(cells("cells"))], externals: [])
}

//// A machine's `initial` holds two notes where the scope's bound gives a list one. The handler that writes a list of two
//// gives the list type slots for them, and changes nothing: the bound is the model's, so check refuses the model.

import tazuna
import tazuna/bag

pub type Data {
  Data(open: bag.Bag(Int))
}

pub type Event {
  Opened(task: Int)
}

pub type Caller {
  User
}

pub type Reminder {
  Reminder(notes: List(String))
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(tasks())], externals: [])
}

pub fn model() -> tazuna.Model {
  tazuna.model(resource_limit: 50_000_000, try_limit: 100_000, scopes: [
    tazuna.scope(
      service: tasks(),
      bounds: tazuna.bounds(max_items: 1, except: []),
      explore: tazuna.explore(
        advances: [],
        values: tazuna.values(ints: [1], strings: [], dates: [], outside_ids: 0),
        except: [],
      ),
    ),
  ])
}

fn tasks() -> tazuna.Service(Data) {
  tazuna.service(
    name: "tasks",
    initial: Data(open: bag.from_list([])),
    apply: apply,
    declarations: [tazuna.declare_command(open())],
    subscriptions: [],
    machines: [remind()],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade_limit: 1,
  )
}

fn apply(_ctx: tazuna.ApplyContext(Data), event: Event) -> Data {
  case event {
    Opened(task) -> Data(open: bag.from_list([task]))
  }
}

fn open() -> tazuna.Command(Data, Event, Caller, Int, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, Int)) {
      Ok([Opened(ctx.payload)])
    },
    ensures: [],
  )
}

fn remind() -> tazuna.Machine(Data, Event) {
  tazuna.machine(
    instances: fn(data: Data) { data.open },
    initial: Reminder(notes: ["opened", "waiting"]),
    on: fn(ctx: tazuna.MachineContext(Data, Int, Reminder), _event: Event) {
      case ctx.state.notes == ["opened", "seen"] {
        True -> tazuna.Enter(Reminder(notes: []))
        False -> tazuna.Stay
      }
    },
    timers: tazuna.no_timers(),
    entry: fn(_ctx) { [] },
    invariants: [],
  )
}

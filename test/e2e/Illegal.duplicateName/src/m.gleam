import gleam/option
import tazuna
import tazuna/bag
import tazuna/duration
import tazuna/table

pub type Data {
  Data(tasks: table.Table(Int, String))
}

pub type Event {
  Added(title: String)
}

pub type Caller {
  User
}

pub type Phase {
  Idle
}

fn send() -> tazuna.ExternalCommand(String, Nil, tazuna.Never) {
  tazuna.external_command()
}

fn apply(ctx: tazuna.ApplyContext(Data), _e: Event) -> Data {
  let r = ctx.data
  r
}

fn add() -> tazuna.Command(
  Data,
  Event,
  Caller,
  String,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(c: tazuna.CommandContext(Data, Caller, String)) {
      Ok([Added(c.payload)])
    },
    ensures: [],
  )
}

fn watch() -> tazuna.Machine(Data, Event) {
  tazuna.machine(
    instances: fn(_data: Data) { bag.from_list([]) },
    initial: Idle,
    on: fn(_ctx, _event) { tazuna.Stay },
    timers: tazuna.no_timers(),
    entry: fn(_ctx) { [] },
    invariants: [],
  )
}

fn notify() -> tazuna.Reaction(Data, Event) {
  tazuna.reaction(react: fn(_c, _e) { [] })
}

fn late() -> tazuna.Deadline(Data, Event) {
  tazuna.deadline(
    after: fn(_e: Event) { False },
    then: fn(_trigger: Event, _e: Event) { False },
    within: duration.milliseconds(1),
    at: fn(_r: Data, _trigger: Event) { option.None },
  )
}

fn tasks(name: String) -> tazuna.Service(Data) {
  tazuna.service(
    name: name,
    initial: Data(tasks: table.new()),
    apply: apply,
    declarations: [
      tazuna.declare_command(add()),
      tazuna.declare_command(add()),
    ],
    subscriptions: [],
    machines: [watch(), watch()],
    reactions: [notify(), notify()],
    invariants: [],
    deadlines: [late(), late()],
    cascade_limit: 10,
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(tasks("tasks"))], externals: [
    tazuna.external(name: "mail", declarations: [
      tazuna.declare_external_command(send()),
      tazuna.declare_external_command(send()),
    ]),
    tazuna.external(name: "tasks", declarations: []),
  ])
}

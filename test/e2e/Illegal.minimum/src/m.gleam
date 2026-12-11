import gleam/option
import tazuna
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

fn remind() -> tazuna.Machine(Data, Event, Int, Phase) {
  tazuna.machine(
    name: "remind",
    instances: fn(r: Data) { table.keys(r.tasks) },
    initial: Idle,
    on: fn(_c, _e) { tazuna.Stay },
    timers: tazuna.timers(
      due: fn(_c: tazuna.TimerContext(Data, Int, Phase)) { option.None },
      lateness: tazuna.late_by_at_most(duration.milliseconds(-1)),
    ),
    entry: fn(_c: tazuna.MachineContext(Data, Int, Phase)) { [] },
    invariants: [],
  )
}

fn tasks(name: String) -> tazuna.Service(Data) {
  tazuna.service(
    name: name,
    initial: Data(tasks: table.new()),
    apply: apply,
    declarations: [tazuna.declare_command(add())],
    subscriptions: [],
    machines: [tazuna.any_machine(remind())],
    reactions: [],
    invariants: [],
    deadlines: [
      tazuna.deadline(
        name: "added",
        after: fn(_e: Event) { True },
        then: fn(_trigger: Event, _e: Event) { True },
        within: duration.milliseconds(-1),
        at: fn(_r: Data, _trigger: Event) { option.None },
      ),
    ],
    cascade_limit: -1,
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(tasks("tasks"))], externals: [])
}

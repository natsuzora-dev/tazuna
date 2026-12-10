import gleam/option.{None}
import tazuna.{type CommandContext}
import tazuna/duration
import tazuna/table.{type Table}

pub type Records {
  Records(tasks: Table(Int, String))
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

fn apply(ctx: tazuna.ApplyContext(Records), _e: Event) -> Records {
  let r = ctx.records
  r
}

fn add() -> tazuna.Command(
  Records,
  Event,
  Caller,
  String,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "add",
    callers: tazuna.outside(User, []),
    accepts: [],
    decide: fn(c: CommandContext(Records, Caller, String)) {
      Ok([Added(c.input)])
    },
    ensures: [],
  )
}

fn remind() -> tazuna.Machine(Records, Event, Int, Phase) {
  tazuna.machine(
    name: "remind",
    instances: fn(r: Records) { table.keys(r.tasks) },
    initial: Idle,
    on: fn(_c, _e) { tazuna.Stay },
    timers: tazuna.timers(
      due: fn(_c: tazuna.TimerContext(Records, Int, Phase)) { None },
      firing: tazuna.late_by_at_most(duration.milliseconds(-1)),
    ),
    effect: fn(_c: tazuna.MachineContext(Records, Int, Phase)) { [] },
    invariants: [],
  )
}

fn tasks(name: String) -> tazuna.Service(Records) {
  tazuna.service(
    name: name,
    initial: Records(tasks: table.new()),
    apply: apply,
    declarations: [tazuna.declare_command(add())],
    subscriptions: [],
    machines: [tazuna.any_machine(remind())],
    reactions: [],
    invariants: [],
    responses: [
      tazuna.response(
        name: "added",
        after: fn(_e: Event) { True },
        then: fn(_trigger: Event, _e: Event) { True },
        within: duration.milliseconds(-1),
        deadline: fn(_r: Records, _trigger: Event) { None },
      ),
    ],
    cascade: -1,
    scenarios: [
      tazuna.scenario(
        name: "back",
        first: tazuna.step_wait(for: duration.milliseconds(-1)),
        others: [],
      ),
    ],
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(tasks("tasks"))], externals: [])
}

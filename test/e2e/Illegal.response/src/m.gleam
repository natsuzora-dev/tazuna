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
    accepts: fn(_t: String) { [] },
    decide: fn(c: CommandContext(Records, Caller, String)) {
      Ok([Added(c.input)])
    },
    ensures: fn(_c, _r) { [] },
  )
}

fn tasks(name: String) -> tazuna.Service(Records) {
  tazuna.service(
    name: name,
    initial: Records(tasks: table.new()),
    apply: apply,
    declarations: [tazuna.declare_command(add())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: fn(_r) { [] },
    responses: [
      tazuna.response(
        name: "added",
        after: fn(_e: Event) { True },
        then: fn(_trigger: Event, _e: Event) { True },
        within: duration.milliseconds(1),
        deadline: fn(_r: Records, _trigger: Event) { None },
      ),
      tazuna.response(
        name: "added",
        after: fn(_e: Event) { True },
        then: fn(_trigger: Event, _e: Event) { True },
        within: duration.milliseconds(5),
        deadline: fn(_r: Records, _trigger: Event) { None },
      ),
    ],
    cascade: 3,
    scenarios: [],
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(tasks("tasks"))], externals: [])
}

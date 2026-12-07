import tazuna.{type CommandContext}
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

fn send() -> tazuna.ExternalCommand(String, Nil, Nil) {
  tazuna.external_command(name: "send")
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

fn notify() -> tazuna.Reaction(Records, Event) {
  tazuna.reaction(name: "notify", react: fn(_c, _e) { [] })
}

fn notify_again() -> tazuna.Reaction(Records, Event) {
  tazuna.reaction(name: "notify", react: fn(_c, _e) { [] })
}

fn tasks(name: String) -> tazuna.Service(Records) {
  tazuna.service(
    name: name,
    initial: Records(tasks: table.new()),
    apply: apply,
    declarations: [
      tazuna.declare_command(add()),
      tazuna.declare_command(add()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [notify(), notify_again()],
    invariants: fn(_r) { [] },
    responses: [],
    cascade: 10,
    scenarios: [],
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(tasks("tasks"))], externals: [
    tazuna.external(name: "mail", declarations: [
      tazuna.declare_external_command(send()),
      tazuna.declare_external_command(send()),
    ]),
  ])
}

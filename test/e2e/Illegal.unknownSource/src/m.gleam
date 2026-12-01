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

fn apply(ctx: tazuna.ApplyContext(Records), _e: Event) -> Records {
  let r = ctx.records
  r
}

fn add() -> tazuna.Command(Records, Event, Caller, String, tazuna.Never) {
  tazuna.command(
    name: "add",
    callers: [tazuna.Outside(User)],
    accepts: fn(_t: String) { [] },
    decide: fn(c: CommandContext(Records, Caller, String)) {
      Ok([Added(c.input)])
    },
    ensures: fn(_c, _r) { [] },
  )
}

/// The clock's ticks carry the time; the subscription below reads them as text.
fn tick() -> tazuna.Source(Int) {
  tazuna.source(name: "tick")
}

fn tasks(name: String) -> tazuna.Service(Records) {
  tazuna.service(
    name: name,
    init: Records(tasks: table.new()),
    apply: apply,
    subscribes: [
      tazuna.subscribe(to: tazuna.source(name: "tick"), wrap: fn(t: String) {
        Added(t)
      }),
    ],
    declares: [tazuna.declare_command(add())],
    machines: [],
    reactions: [],
    invariants: fn(_r) { [] },
    responses: [],
    cascade: 10,
    scenarios: [],
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.erase_service(tasks("tasks"))], externals: [
    tazuna.external(name: "clock", declares: [tazuna.declare_source(tick())]),
  ])
}

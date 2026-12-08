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

/// The clock's ticks carry the time; the subscription below reads them as text.
fn tick() -> tazuna.Source(Clock, Int) {
  tazuna.source(name: "tick")
}

fn tasks(name: String) -> tazuna.Service(Records) {
  tazuna.service(
    name: name,
    initial: Records(tasks: table.new()),
    apply: apply,
    declarations: [tazuna.declare_command(add())],
    subscriptions: [
      tazuna.subscribe(to: tazuna.source(name: "tick"), wrap: fn(t: String) {
        Added(t)
      }),
    ],
    machines: [],
    reactions: [],
    invariants: [],
    responses: [],
    cascade: 10,
    scenarios: [],
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(tasks("tasks"))], externals: [
    tazuna.external(owner: Clock, name: "clock", declarations: [
      tazuna.declare_source(tick()),
    ]),
  ])
}

pub type Clock {
  Clock
}

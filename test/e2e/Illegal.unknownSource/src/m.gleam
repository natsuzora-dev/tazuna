import tazuna
import tazuna/table

pub type Records {
  Records(tasks: table.Table(Int, String))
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
    callers: tazuna.outside(User, []),
    accepts: [],
    decide: fn(c: tazuna.CommandContext(Records, Caller, String)) {
      Ok([Added(c.input)])
    },
    ensures: [],
  )
}

/// The clock's ticks, which the clock lists.
fn tick() -> tazuna.Source(Int) {
  tazuna.source()
}

/// Ticks as text, which nothing lists: the subscription below names them.
fn tick_text() -> tazuna.Source(String) {
  tazuna.source()
}

fn tasks(name: String) -> tazuna.Service(Records) {
  tazuna.service(
    name: name,
    initial: Records(tasks: table.new()),
    apply: apply,
    declarations: [tazuna.declare_command(add())],
    subscriptions: [
      tazuna.subscribe(to: tick_text(), wrap: fn(t: String) { Added(t) }),
    ],
    machines: [],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade: 10,
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(tasks("tasks"))], externals: [
    tazuna.external(name: "clock", declarations: [
      tazuna.declare_source(tick()),
    ]),
  ])
}

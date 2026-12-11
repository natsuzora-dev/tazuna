import tazuna
import tazuna/table

pub type Records {
  Records(tasks: table.Table(List(Int), String))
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
    accepts: unseen(table.new()),
    decide: fn(c: tazuna.CommandContext(Records, Caller, String)) {
      Ok([Added(c.input)])
    },
    ensures: [],
  )
}

/// A rule whose function captures a table keyed by lists.
fn unseen(seen: table.Table(List(Int), Int)) -> List(tazuna.Rule(String)) {
  [
    tazuna.rule("unseen", fn(_title: String) {
      let _ = seen
      True
    }),
  ]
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
    invariants: [],
    deadlines: [],
    cascade: 10,
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(tasks("tasks"))], externals: [])
}

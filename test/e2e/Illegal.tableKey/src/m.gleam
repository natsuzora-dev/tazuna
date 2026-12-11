import tazuna
import tazuna/table

pub type Data {
  Data(tasks: table.Table(List(Int), String))
}

pub type Event {
  Added(title: String)
}

pub type Caller {
  User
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
    validates: unseen(table.new()),
    decide: fn(c: tazuna.CommandContext(Data, Caller, String)) {
      Ok([Added(c.payload)])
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

fn tasks(name: String) -> tazuna.Service(Data) {
  tazuna.service(
    name: name,
    initial: Data(tasks: table.new()),
    apply: apply,
    declarations: [tazuna.declare_command(add())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade_limit: 10,
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(tasks("tasks"))], externals: [])
}

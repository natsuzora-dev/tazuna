import tazuna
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

fn notify() -> tazuna.Reaction(Data, Event) {
  tazuna.reaction(name: "notify", react: fn(_c, _e) { [] })
}

fn notify_again() -> tazuna.Reaction(Data, Event) {
  tazuna.reaction(name: "notify", react: fn(_c, _e) { [] })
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
    machines: [],
    reactions: [notify(), notify_again()],
    invariants: [],
    deadlines: [],
    cascade_limit: 10,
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

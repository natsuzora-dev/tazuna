import tazuna

pub type Data {
  Data(sent: Int)
}

pub type Event {
  Sent
}

fn apply(ctx: tazuna.ApplyContext(Data), _e: Event) -> Data {
  let r = ctx.data
  Data(sent: r.sent + 1)
}

pub type Caller {
  User
}

fn bump() -> tazuna.Command(
  Data,
  Event,
  Caller,
  Int,
  tazuna.Never,
  tazuna.OwnAllowed,
) {
  tazuna.command(
    callers: tazuna.outside_and_own(User, []),
    validates: [],
    decide: fn(_c: tazuna.CommandContext(Data, Caller, Int)) { Ok([Sent]) },
    ensures: [],
  )
}

fn ping() -> tazuna.ExternalCommand(Int, Nil, tazuna.Never) {
  tazuna.external_command()
}

fn again() -> tazuna.Reaction(Data, Event) {
  tazuna.reaction(
    name: "again",
    react: fn(_c: tazuna.ReactionContext(Data), _e: Event) {
      [
        tazuna.request_external_command(
          command: ping(),
          payload: 1,
          on_response: fn(_a) { [] },
        ),
        tazuna.request_command(command: bump(), payload: 1, on_response: fn(_a) {
          []
        }),
      ]
    },
  )
}

fn mail(name: String) -> tazuna.Service(Data) {
  tazuna.service(
    name: name,
    initial: Data(sent: 0),
    apply: apply,
    declarations: [],
    subscriptions: [],
    machines: [],
    reactions: [again()],
    invariants: [],
    deadlines: [],
    cascade_limit: 10,
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(mail("mail"))], externals: [
    tazuna.external(name: "pinger", declarations: []),
  ])
}

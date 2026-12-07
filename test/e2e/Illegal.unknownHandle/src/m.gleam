import tazuna.{type CommandContext}

pub type Records {
  Records(sent: Int)
}

pub type Event {
  Sent
}

fn apply(ctx: tazuna.ApplyContext(Records), _e: Event) -> Records {
  let r = ctx.records
  Records(sent: r.sent + 1)
}

pub type Caller {
  User
}

fn bump() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Int,
  tazuna.Never,
  tazuna.Sendable,
) {
  tazuna.command(
    name: "bump",
    callers: tazuna.outside_and_own(User, []),
    accepts: fn(_n) { [] },
    decide: fn(_c: CommandContext(Records, Caller, Int)) { Ok([Sent]) },
    ensures: fn(_c, _r) { [] },
  )
}

fn ping() -> tazuna.ExternalCommand(Int, Nil, Nil) {
  tazuna.external_command(name: "ping")
}

fn again() -> tazuna.Reaction(Records, Event) {
  tazuna.reaction(
    name: "again",
    react: fn(_c: tazuna.ReactionContext(Records), _e: Event) {
      [
        tazuna.request_command(command: ping(), input: 1, on_answer: fn(_a) {
          []
        }),
        tazuna.send_command(command: bump(), input: 1, on_answer: fn(_a) { [] }),
      ]
    },
  )
}

fn mail(name: String) -> tazuna.Service(Records) {
  tazuna.service(
    name: name,
    initial: Records(sent: 0),
    apply: apply,
    declarations: [],
    subscriptions: [],
    machines: [],
    reactions: [again()],
    invariants: fn(_r) { [] },
    responses: [],
    cascade: 10,
    scenarios: [],
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(mail("mail"))], externals: [])
}

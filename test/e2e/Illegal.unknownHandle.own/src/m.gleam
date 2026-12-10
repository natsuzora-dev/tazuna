import tazuna.{type CommandContext}

pub type Records {
  Records(total: Int)
}

pub type Event {
  Added(amount: Int)
}

pub type Caller {
  User
}

pub type Rejection {
  TooBig
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [])
}

fn counter() -> tazuna.Service(Records) {
  tazuna.service(
    name: "counter",
    initial: Records(total: 0),
    apply: apply,
    declarations: [tazuna.declare_command(add())],
    subscriptions: [],
    machines: [],
    reactions: [again()],
    invariants: [],
    deadlines: [],
    cascade: 3,
    scenarios: [],
  )
}

fn apply(ctx: tazuna.ApplyContext(Records), event: Event) -> Records {
  case event {
    Added(n) -> Records(total: ctx.records.total + n)
  }
}

fn decide(
  ctx: CommandContext(Records, Caller, Int),
) -> Result(List(Event), Rejection) {
  use <- tazuna.require(ctx.input < 100, or: TooBig)
  Ok([Added(ctx.input)])
}

fn add() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Int,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "add",
    callers: tazuna.outside(User, []),
    accepts: [],
    decide: decide,
    ensures: [],
  )
}

fn add_own() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Int,
  Rejection,
  tazuna.Sendable,
) {
  tazuna.command(
    name: "add",
    callers: tazuna.own(),
    accepts: [],
    decide: decide,
    ensures: [],
  )
}

fn again() -> tazuna.Reaction(Records, Event) {
  tazuna.reaction(
    name: "again",
    react: fn(_ctx: tazuna.ReactionContext(Records), event: Event) {
      case event {
        Added(n) if n > 0 -> [
          tazuna.send_command(command: add_own(), input: 0, on_answer: fn(_a) {
            []
          }),
        ]
        _ -> []
      }
    },
  )
}

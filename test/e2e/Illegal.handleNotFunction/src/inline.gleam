import tazuna

pub type Data {
  Data(total: Int)
}

pub type Event {
  Added(amount: Int)
}

pub type Caller {
  User
}

fn apply(ctx: tazuna.ApplyContext(Data), e: Event) -> Data {
  let r = ctx.data
  case e {
    Added(n) -> Data(total: r.total + n)
  }
}

fn add() -> tazuna.Command(
  Data,
  Event,
  Caller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(c: tazuna.CommandContext(Data, Caller, Int)) {
      Ok([Added(c.payload)])
    },
    ensures: [],
  )
}

fn counter() -> tazuna.Service(Data) {
  tazuna.service(
    name: "counter",
    initial: Data(total: 0),
    apply: apply,
    declarations: [tazuna.declare_command(add())],
    subscriptions: [
      // No handle: the source is made where it is used, in no function of its own.
      tazuna.subscribe(to: tazuna.topic(), wrap: Added),
    ],
    machines: [],
    reactions: [],
    invariants: [],
    deadlines: [],
    cascade_limit: 3,
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [])
}

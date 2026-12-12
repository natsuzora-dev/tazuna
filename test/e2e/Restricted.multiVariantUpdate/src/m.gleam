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

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [])
}

fn counter() -> tazuna.Service(Data) {
  tazuna.service(
    name: "counter",
    initial: Data(total: 0),
    apply: fn(ctx: tazuna.ApplyContext(Data), event: Event) {
      let Added(n) = event
      Data(total: ctx.data.total + n)
    },
    declarations: [tazuna.declare_command(add())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [
      tazuna.rule("under_50", fn(data: Data) { data.total < 50 }),
    ],
    deadlines: [],
    cascade_limit: 3,
  )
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
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, Int)) {
      Ok([Added(ctx.payload)])
    },
    ensures: [],
  )
}

pub type Shape {
  Square(side: Int, corners: Int)
  Circle(side: Int)
}

pub fn grown(shape: Shape) -> Shape {
  case shape {
    Square(..) as square -> Square(..square, side: square.side + 1)
    Circle(..) -> shape
  }
}

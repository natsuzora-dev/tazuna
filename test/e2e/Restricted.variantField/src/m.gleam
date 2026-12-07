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

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter())], externals: [])
}

fn counter() -> tazuna.Service(Records) {
  tazuna.service(
    name: "counter",
    initial: Records(total: 0),
    apply: fn(ctx: tazuna.ApplyContext(Records), event: Event) {
      let Added(n) = event
      Records(total: ctx.records.total + n)
    },
    declarations: [tazuna.declare_command(add())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: fn(records: Records) { [#("under 50", records.total < 50)] },
    responses: [],
    cascade: 3,
    scenarios: [],
  )
}

fn add() -> tazuna.Command(Records, Event, Caller, Int, Nil, tazuna.OutsideOnly) {
  tazuna.command(
    name: "add",
    callers: tazuna.outside(User, []),
    accepts: fn(_n) { [] },
    decide: fn(ctx: CommandContext(Records, Caller, Int)) {
      Ok([Added(ctx.input)])
    },
    ensures: fn(_ctx, _records) { [] },
  )
}

pub type Shape {
  Square(side: Int, corners: Int)
  Circle(side: Int)
}

pub fn corners(shape: Shape) -> Int {
  case shape {
    Square(..) as square -> square.corners
    Circle(..) -> 0
  }
}

//// Step 2 passes an id `open` made but no line showed, and step 4 breaks the invariant: the unshown id comes first,
//// since no step can process it.

import tazuna.{type CommandContext, type Id}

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
  tazuna.spec(services: [tazuna.any_service(box())], externals: [])
}

fn box() -> tazuna.Service(Records) {
  tazuna.service(
    name: "box",
    initial: Records(total: 0),
    apply: fn(ctx: tazuna.ApplyContext(Records), event: Event) {
      let Added(n) = event
      Records(total: ctx.records.total + n)
    },
    declarations: [
      tazuna.declare_command(open()),
      tazuna.declare_command(tag()),
      tazuna.declare_command(bump()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [
      tazuna.rule("under 2", fn(records: Records) { records.total < 2 }),
    ],
    deadlines: [],
    cascade: 3,
    scenarios: [basic()],
  )
}

fn open() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Nil,
  Nil,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "open",
    callers: tazuna.outside(User, []),
    accepts: [],
    decide: fn(ctx: CommandContext(Records, Caller, Nil)) {
      let _made = new_box(ctx.fresh)
      Ok([Added(0)])
    },
    ensures: [],
  )
}

fn tag() -> tazuna.Command(Records, Event, Caller, Id, Nil, tazuna.OutsideOnly) {
  tazuna.command(
    name: "tag",
    callers: tazuna.outside(User, []),
    accepts: [],
    decide: fn(_ctx: CommandContext(Records, Caller, Id)) { Ok([Added(0)]) },
    ensures: [],
  )
}

fn bump() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Nil,
  Nil,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "bump",
    callers: tazuna.outside(User, []),
    accepts: [],
    decide: fn(_ctx: CommandContext(Records, Caller, Nil)) { Ok([Added(1)]) },
    ensures: [],
  )
}

fn basic() -> tazuna.Scenario(Records, Event, Caller) {
  tazuna.scenario(
    name: "basic",
    first: {
      use made <- tazuna.step_command_then(
        command: open(),
        caller: User,
        input: Nil,
      )
      [
        tazuna.step_command(command: tag(), caller: User, input: new_box(made)),
        tazuna.step_command(command: bump(), caller: User, input: Nil),
        tazuna.step_command(command: bump(), caller: User, input: Nil),
      ]
    },
    others: [],
  )
}

fn new_box(fresh: tazuna.Fresh) -> Id {
  tazuna.fresh(fresh, "box")
}

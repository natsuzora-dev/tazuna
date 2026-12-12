//// Names an id cannot hold as written: a capital, a space, the two characters
//// an id parts its names by, a leading digit, and the empty name.

import gleam/option
import tazuna
import tazuna/bag
import tazuna/duration

pub type Data {
  Data(n: Int)
}

pub type Event {
  Tagged(tag_id: tazuna.Id)
}

pub type Caller {
  User
}

pub type Phase {
  Idle
}

fn apply(ctx: tazuna.ApplyContext(Data), e: Event) -> Data {
  let r = ctx.data
  case e {
    Tagged(_) -> Data(n: r.n + 1)
  }
}

fn label() -> tazuna.Command(
  Data,
  Event,
  Caller,
  Int,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [
      tazuna.rule("1_or_more", fn(n: Int) { n > 0 }),
      tazuna.rule("under/ten-thousand", fn(n: Int) { n < 10_000 }),
    ],
    decide: fn(c: tazuna.CommandContext(Data, Caller, Int)) {
      Ok([Tagged(tazuna.fresh(c.fresh, "new tag"))])
    },
    ensures: [tazuna.rule("", fn(_after) { True })],
  )
}

fn watch() -> tazuna.Machine(Data, Event) {
  tazuna.machine(
    instances: fn(_data: Data) { bag.from_list([]) },
    initial: Idle,
    on: fn(_ctx, _event) { tazuna.Stay },
    timers: tazuna.no_timers(),
    entry: fn(_ctx) { [] },
    invariants: [],
  )
}

fn tagged_in_time() -> tazuna.Deadline(Data, Event) {
  tazuna.deadline(
    after: fn(_event) { False },
    then: fn(_trigger, _event) { False },
    within: duration.seconds(1),
    at: fn(_data: Data, _event: Event) { option.None },
  )
}

fn svc() -> tazuna.Service(Data) {
  tazuna.service(
    name: "Tags",
    initial: Data(n: 0),
    apply: apply,
    declarations: [tazuna.declare_command(label())],
    subscriptions: [],
    machines: [watch()],
    reactions: [],
    invariants: [tazuna.rule("n.is_not_negative", fn(r: Data) { r.n >= 0 })],
    deadlines: [tagged_in_time()],
    cascade_limit: 1,
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(svc())], externals: [
    tazuna.external(name: "mail_er2", declarations: []),
  ])
}

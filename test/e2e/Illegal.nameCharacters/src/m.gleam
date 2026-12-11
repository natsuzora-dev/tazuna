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
    validates: [tazuna.rule("1_or_more", fn(n: Int) { n > 0 })],
    decide: fn(c: tazuna.CommandContext(Data, Caller, Int)) {
      Ok([Tagged(tazuna.fresh(c.fresh, "new tag"))])
    },
    ensures: [],
  )
}

fn watch() -> tazuna.Machine(Data, Event, Int, Phase) {
  tazuna.machine(
    name: "watch/all",
    instances: fn(_data: Data) { bag.from_list([]) },
    initial: Idle,
    on: fn(_ctx, _event) { tazuna.Stay },
    timers: tazuna.no_timers(),
    entry: fn(_ctx) { [] },
    invariants: [],
  )
}

fn svc() -> tazuna.Service(Data) {
  tazuna.service(
    name: "Tags",
    initial: Data(n: 0),
    apply: apply,
    declarations: [tazuna.declare_command(label())],
    subscriptions: [],
    machines: [tazuna.any_machine(watch())],
    reactions: [tazuna.reaction(name: "", react: fn(_ctx, _event) { [] })],
    invariants: [tazuna.rule("n.is_not_negative", fn(r: Data) { r.n >= 0 })],
    deadlines: [
      tazuna.deadline(
        name: "tagged-in-time",
        after: fn(_event) { False },
        then: fn(_trigger, _event) { False },
        within: duration.seconds(1),
        at: fn(_data: Data, _event: Event) { option.None },
      ),
    ],
    cascade_limit: 1,
  )
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(svc())], externals: [
    tazuna.external(name: "mail_er2", declarations: []),
  ])
}

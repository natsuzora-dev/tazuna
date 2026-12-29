//// The data may hold more items than an input: `kept` has a bound of its own. An input that takes a whole collection of
//// the data still holds at most `max_items`.

import tazuna
import tazuna/bag

pub type Data {
  Data(kept: bag.Bag(Int), sent: Int)
}

pub type Event {
  Kept(item: Int)
  Sent(count: Int)
}

pub type Caller {
  User
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(outbox())], externals: [])
}

pub fn model() -> tazuna.Model {
  tazuna.model([
    tazuna.scope(
      service: outbox(),
      bounds: tazuna.bounds(max_items: 1, except: [
        tazuna.bound(of: fn(data: Data) { data.kept }, max_items: 3),
      ]),
      values: [],
    ),
  ])
}

fn outbox() -> tazuna.Service(Data) {
  tazuna.service(
    name: "outbox",
    initial: Data(kept: bag.from_list([]), sent: 0),
    apply: apply,
    declarations: [
      tazuna.declare_command(keep()),
      tazuna.declare_command(send()),
    ],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [
      tazuna.rule("one_at_a_time", fn(data: Data) { data.sent <= 1 }),
    ],
    deadlines: [],
    cascade_limit: 0,
  )
}

fn apply(ctx: tazuna.ApplyContext(Data), event: Event) -> Data {
  let data = ctx.data
  case event {
    Kept(n) -> Data(..data, kept: bag.insert(data.kept, n))
    Sent(n) -> Data(..data, sent: n)
  }
}

fn keep() -> tazuna.Command(Data, Event, Caller, Int, tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, Int)) {
      Ok([Kept(ctx.payload)])
    },
    ensures: [],
  )
}

fn send() -> tazuna.Command(Data, Event, Caller, bag.Bag(Int), tazuna.Never) {
  tazuna.command(
    callers: tazuna.outside(User, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, bag.Bag(Int))) {
      Ok([Sent(bag.size(ctx.payload))])
    },
    ensures: [],
  )
}

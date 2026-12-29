//// Two models of one spec, whose examples share a directory. old/ holds what the wide one writes, whose runs pay three
//// coins at once: none of them is a run of the narrow one.

import tazuna
import tazuna/bag

pub type Data {
  Data(paid: Int, receipts: bag.Bag(Int))
}

pub type Event {
  Paid(coins: Int)
}

pub type Caller {
  Driver
}

pub type Rejection {
  Jammed
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(meter())], externals: [])
}

pub fn wide() -> tazuna.Model {
  tazuna.model([
    tazuna.scope(
      service: meter(),
      bounds: tazuna.bounds(max_items: 4, except: []),
      values: [],
    ),
  ])
}

pub fn narrow() -> tazuna.Model {
  tazuna.model([
    tazuna.scope(
      service: meter(),
      bounds: tazuna.bounds(max_items: 2, except: []),
      values: [],
    ),
  ])
}

fn meter() -> tazuna.Service(Data) {
  tazuna.service(
    name: "meter",
    initial: Data(paid: 0, receipts: bag.from_list([])),
    apply: apply,
    declarations: [tazuna.declare_command(pay())],
    subscriptions: [],
    machines: [],
    reactions: [],
    invariants: [
      tazuna.rule("at_most_two", fn(data: Data) { data.paid <= 2 }),
    ],
    deadlines: [],
    cascade_limit: 0,
  )
}

fn apply(ctx: tazuna.ApplyContext(Data), event: Event) -> Data {
  case event {
    Paid(n) -> Data(paid: n, receipts: bag.insert(ctx.data.receipts, n))
  }
}

fn pay() -> tazuna.Command(Data, Event, Caller, List(Int), Rejection) {
  tazuna.command(
    callers: tazuna.outside(Driver, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(Data, Caller, List(Int))) {
      let coins = bag.size(bag.from_list(ctx.payload))
      case coins > 3 {
        True -> Error(Jammed)
        False -> Ok([Paid(coins)])
      }
    },
    ensures: [],
  )
}

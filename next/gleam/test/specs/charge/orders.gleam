//// Takes an order and asks payments to charge it.

import specs/charge/topics.{
  type Charge, type ChargeReply, Charge, Charged, Declined,
}
import tazuna.{
  type Ask, type Id, type Input, type Output, type Past, type Rule, type Service,
  type Step, AtMost,
}
import tazuna/bag
import tazuna/duration
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

pub type Data {
  Data(orders: Table(Id, State))
}

pub type State {
  WaitsForPayment
  Paid
  Cancelled
}

pub type Event {
  Placed(order: Id, amount: Int)
  WasPaid(order: Id)
  WasCancelled(order: Id)
}

pub type Caller {
  Customer
}

pub fn service() -> Service {
  tazuna.service(
    "orders",
    start: Data(orders: table.new()),
    apply: apply,
    inputs: [place(), hear_charge_answer()],
    outputs: [ask_charge()],
    always: [],
    deadlines: [],
    own_deadlines: [],
  )
}

fn apply(data: Data, event: Event) -> Data {
  let set = fn(order, state) {
    Data(orders: table.insert(data.orders, order, state))
  }
  case event {
    Placed(order:, ..) -> set(order, WaitsForPayment)
    WasPaid(order:) -> set(order, Paid)
    WasCancelled(order:) -> set(order, Cancelled)
  }
}

// Inputs

fn place() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Customer },
    requires: [amount_is_positive()],
    events: fn(_data, ask: Ask(Caller, Int), step: Step) {
      Ok([Placed(tazuna.new_id(step, "order"), ask.what)])
    },
    ensures: [],
  )
}

fn amount_is_positive() -> Rule(fn(Int) -> Bool) {
  tazuna.rule(fn(amount: Int) { amount > 0 })
}

fn hear_charge_answer() -> Input(Data, Event) {
  tazuna.on_message(
    from: topics.charge_replies(),
    late_by: AtMost(duration.minutes(1)),
    events: fn(_data, reply: ChargeReply, _step) {
      case reply {
        Charged(charge:) -> [WasPaid(charge.order)]
        Declined(charge:) -> [WasCancelled(charge.order)]
      }
    },
  )
}

// Outputs

fn ask_charge() -> Output(Data, Event) {
  tazuna.send(
    to: topics.charges(),
    messages: fn(event) {
      bag.from_list(case event {
        Placed(order:, amount:) -> [Charge(order:, amount:)]
        WasPaid(..) | WasCancelled(..) -> []
      })
    },
    promises: [one_charge_for_an_order()],
  )
}

fn one_charge_for_an_order() -> Rule(fn(Charge, Instant, Past) -> Bool) {
  tazuna.rule(fn(asked: Charge, _sent_at, past) {
    !bag.any(tazuna.history(past, topics.charges()), satisfying: fn(earlier) {
      earlier.message.order == asked.order
    })
  })
}

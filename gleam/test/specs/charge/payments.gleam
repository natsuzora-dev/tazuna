//// Charges a customer when orders asks. It asks the card company first, so
//// its own answer leaves later.

import gleam/option.{Some}
import specs/charge/topics.{
  type CardReply, type Charge, type ChargeReply, type TakeMoney, Charge, Charged,
  Declined, Refused, TakeMoney, Taken,
}
import tazuna.{
  type Deadline, type Id, type Input, type Output, type OwnPast, type Past,
  type Rule, type Service, AtMost,
}
import tazuna/bag
import tazuna/duration
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

/// Each order that a charge was asked for. A message may arrive twice, so a
/// settled one stays.
pub type Data {
  Data(orders: Table(Id, Standing))
}

pub type Standing {
  WaitsForCard(amount: Int)
  Settled
}

pub type Event {
  ChargeAsked(order: Id, amount: Int)
  ChargeSettled(order: Id, amount: Int, with: CardReply)
}

pub fn service() -> Service {
  tazuna.service(
    "payments",
    start: Data(orders: table.new()),
    apply: apply,
    inputs: [hear_charge(), hear_card()],
    outputs: [ask_card(), answer_charge()],
    always: [
      each_order_stands_as_was_told(),
      each_order_told_of_is_known(),
      a_charge_heard_is_answered_or_waits_in_time(),
      a_card_reply_heard_settled_its_order(),
    ],
    deadlines: [each_charge_is_answered_in_ten_minutes()],
    own_deadlines: [],
  )
}

fn apply(data: Data, event: Event) -> Data {
  case event {
    ChargeAsked(order:, amount:) ->
      Data(orders: table.insert(data.orders, order, WaitsForCard(amount)))
    ChargeSettled(order:, ..) ->
      Data(orders: table.insert(data.orders, order, Settled))
  }
}

// Inputs

fn hear_charge() -> Input(Data, Event) {
  tazuna.on_message(
    from: topics.charges(),
    late_by: AtMost(duration.minutes(1)),
    events: fn(data: Data, asked: Charge, _step) {
      case table.get(data.orders, asked.order) {
        Ok(_) -> []
        Error(Nil) -> [ChargeAsked(asked.order, asked.amount)]
      }
    },
  )
}

fn hear_card() -> Input(Data, Event) {
  tazuna.on_message(
    from: topics.card_replies(),
    late_by: AtMost(duration.minutes(1)),
    events: fn(data: Data, reply: CardReply, _step) {
      case table.get(data.orders, reply.asked.order) {
        Ok(WaitsForCard(amount)) -> [
          ChargeSettled(reply.asked.order, amount, with: reply),
        ]
        Ok(Settled) | Error(Nil) -> []
      }
    },
  )
}

// Outputs

fn ask_card() -> Output(Data, Event) {
  tazuna.send(
    to: topics.card_orders(),
    messages: fn(event) {
      bag.from_list(case event {
        ChargeAsked(order:, amount:) -> [TakeMoney(order:, amount:)]
        ChargeSettled(..) -> []
      })
    },
    promises: [only_what_orders_asked_for(), one_card_order_for_an_order()],
  )
}

fn only_what_orders_asked_for() -> Rule(fn(TakeMoney, Instant, Past) -> Bool) {
  tazuna.rule(fn(asked: TakeMoney, _sent_at, past) {
    bag.any(tazuna.history(past, topics.charges()), satisfying: fn(sent) {
      sent.message == Charge(asked.order, asked.amount)
    })
  })
}

fn one_card_order_for_an_order() -> Rule(fn(TakeMoney, Instant, Past) -> Bool) {
  tazuna.rule(fn(asked: TakeMoney, _sent_at, past) {
    !bag.any(tazuna.history(past, topics.card_orders()), satisfying: fn(sent) {
      sent.message.order == asked.order
    })
  })
}

fn answer_charge() -> Output(Data, Event) {
  tazuna.send(
    to: topics.charge_replies(),
    messages: fn(event) {
      bag.from_list(case event {
        ChargeAsked(..) -> []
        ChargeSettled(order:, amount:, with:) -> {
          let charge = Charge(order:, amount:)
          case with {
            Taken(..) -> [Charged(charge:)]
            Refused(..) -> [Declined(charge:)]
          }
        }
      })
    },
    promises: [only_what_was_asked(), one_reply_for_a_charge()],
  )
}

fn only_what_was_asked() -> Rule(fn(ChargeReply, Instant, Past) -> Bool) {
  tazuna.rule(fn(reply: ChargeReply, _sent_at, past) {
    bag.any(tazuna.history(past, topics.charges()), satisfying: fn(sent) {
      sent.message == reply.charge
    })
  })
}

fn one_reply_for_a_charge() -> Rule(fn(ChargeReply, Instant, Past) -> Bool) {
  tazuna.rule(fn(reply: ChargeReply, _sent_at, past) {
    !bag.any(
      tazuna.history(past, topics.charge_replies()),
      satisfying: fn(sent) { sent.message.charge == reply.charge },
    )
  })
}

// Always

fn each_order_stands_as_was_told() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    table.all(data.orders, satisfying: fn(order, standing) {
      case standing {
        WaitsForCard(amount:) ->
          was_asked(own.shared, TakeMoney(order:, amount:), fn(_at) { True })
          && !was_answered(own.shared, order)
        Settled -> was_answered(own.shared, order)
      }
    })
  })
}

fn each_order_told_of_is_known() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    let is_known = fn(order) { table.get(data.orders, order) != Error(Nil) }
    bag.all(
      tazuna.history(own.shared, topics.card_orders()),
      satisfying: fn(sent) { is_known(sent.message.order) },
    )
    && bag.all(
      tazuna.history(own.shared, topics.charge_replies()),
      satisfying: fn(sent) { is_known(sent.message.charge.order) },
    )
  })
}

fn a_charge_heard_is_answered_or_waits_in_time() -> Rule(
  fn(Data, OwnPast(Event)) -> Bool,
) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    bag.all(tazuna.heard(own, topics.charges()), satisfying: fn(heard) {
      let Charge(order:, amount:) = heard.message
      let latest = instant.add(heard.at, duration.minutes(1))
      was_answered(own.shared, order)
      || {
        table.get(data.orders, order) == Ok(WaitsForCard(amount))
        && was_asked(own.shared, TakeMoney(order:, amount:), fn(at) {
          !instant.is_after(at, latest)
        })
      }
    })
  })
}

fn a_card_reply_heard_settled_its_order() -> Rule(
  fn(Data, OwnPast(Event)) -> Bool,
) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    bag.all(tazuna.heard(own, topics.card_replies()), satisfying: fn(heard) {
      table.get(data.orders, heard.message.asked.order) == Ok(Settled)
    })
  })
}

fn was_asked(past: Past, asked: TakeMoney, when: fn(Instant) -> Bool) -> Bool {
  bag.any(tazuna.history(past, topics.card_orders()), satisfying: fn(sent) {
    sent.message == asked && when(sent.at)
  })
}

fn was_answered(past: Past, order: Id) -> Bool {
  bag.any(tazuna.history(past, topics.charge_replies()), satisfying: fn(sent) {
    sent.message.charge.order == order
  })
}

// Deadlines

fn each_charge_is_answered_in_ten_minutes() -> Deadline(Past) {
  tazuna.deadline(
    after: topics.charges(),
    by: fn(_asked, sent_at) { Some(instant.add(sent_at, duration.minutes(10))) },
    done: fn(asked, past) {
      bag.any(
        tazuna.history(past, topics.charge_replies()),
        satisfying: fn(answer) { answer.message.charge == asked },
      )
    },
  )
}

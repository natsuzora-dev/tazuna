import gleam/option.{Some}
import specs/charge/orders
import specs/charge/payments
import specs/charge/topics.{type CardReply}
import tazuna.{type Deadline, type Past, type Rule}
import tazuna/bag
import tazuna/duration
import tazuna/instant.{type Instant}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [orders.service(), payments.service()], externals: [
    card_company(),
  ])
}

/// All that this spec counts on from the card company.
fn card_company() -> tazuna.External {
  tazuna.external(
    "card_company",
    inputs: [tazuna.receives(from: topics.card_orders())],
    outputs: [
      tazuna.sends(to: topics.card_replies(), promises: [
        only_what_was_asked(),
        one_reply_for_an_order(),
      ]),
    ],
    deadlines: [answers_in_five_minutes()],
  )
}

pub fn small() -> tazuna.Model {
  tazuna.model(at_most: 2, except: [], values: [])
}

fn answers_in_five_minutes() -> Deadline(Past) {
  tazuna.deadline(
    after: topics.card_orders(),
    by: fn(_asked, sent_at) { Some(instant.add(sent_at, duration.minutes(5))) },
    done: fn(asked, past) {
      bag.any(
        tazuna.history(past, topics.card_replies()),
        satisfying: fn(answer) { answer.message.asked == asked },
      )
    },
  )
}

fn only_what_was_asked() -> Rule(fn(CardReply, Instant, Past) -> Bool) {
  tazuna.rule(fn(reply: CardReply, _sent_at, past) {
    bag.any(tazuna.history(past, topics.card_orders()), satisfying: fn(sent) {
      sent.message == reply.asked
    })
  })
}

fn one_reply_for_an_order() -> Rule(fn(CardReply, Instant, Past) -> Bool) {
  tazuna.rule(fn(reply: CardReply, _sent_at, past) {
    !bag.any(tazuna.history(past, topics.card_replies()), satisfying: fn(sent) {
      sent.message.asked == reply.asked
    })
  })
}

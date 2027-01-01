//// The payment gateway: what payments asks it, and what we count on from it.

import gleam/option.{None, Some}
import tazuna.{
  type Deadline, type External, type Id, type Past, type Rule, type Topic,
}
import tazuna/bag
import tazuna/duration
import tazuna/instant.{type Instant}

pub type Request {
  Charge(order: Id, amount: Int)
  Refund(order: Id, amount: Int)
}

pub type Reply {
  Charged(order: Id, amount: Int)
  Declined(order: Id, amount: Int)
}

pub fn gateway_requests() -> Topic(Request) {
  tazuna.topic()
}

pub fn gateway_replies() -> Topic(Reply) {
  tazuna.topic()
}

pub fn external() -> External {
  tazuna.external(
    "payment_gateway",
    inputs: [tazuna.receives(from: gateway_requests())],
    outputs: [
      tazuna.sends(to: gateway_replies(), promises: [
        only_what_was_asked_is_answered(),
        every_charge_is_answered_once(),
      ]),
    ],
    deadlines: [every_charge_is_answered_in_5_minutes()],
  )
}

fn only_what_was_asked_is_answered() -> Rule(fn(Reply, Instant, Past) -> Bool) {
  tazuna.rule(fn(reply: Reply, _sent_at, past) {
    was_asked(past, Charge(order: reply.order, amount: reply.amount))
  })
}

fn every_charge_is_answered_once() -> Rule(fn(Reply, Instant, Past) -> Bool) {
  tazuna.rule(fn(reply: Reply, _sent_at, past) {
    !bag.any(tazuna.history(past, gateway_replies()), satisfying: fn(sent) {
      sent.message.order == reply.order
    })
  })
}

fn every_charge_is_answered_in_5_minutes() -> Deadline(Past) {
  tazuna.deadline(
    after: gateway_requests(),
    by: fn(request: Request, sent_at: Instant) {
      case request {
        Charge(..) -> Some(instant.add(sent_at, duration.minutes(5)))
        Refund(..) -> None
      }
    },
    done: fn(request: Request, past: Past) {
      has_replied(past, Charged(request.order, request.amount))
      || has_replied(past, Declined(request.order, request.amount))
    },
  )
}

pub fn was_asked(past: Past, request: Request) -> Bool {
  bag.any(tazuna.history(past, gateway_requests()), satisfying: fn(sent) {
    sent.message == request
  })
}

pub fn has_replied(past: Past, reply: Reply) -> Bool {
  bag.any(tazuna.history(past, gateway_replies()), satisfying: fn(sent) {
    sent.message == reply
  })
}

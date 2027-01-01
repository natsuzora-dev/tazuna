//// What orders tells the other services, and what they may rest on.

import gleam/option.{None, Some}
import tazuna.{type Deadline, type Id, type Past, type Rule, type Topic}
import tazuna/bag.{type Bag}
import tazuna/duration
import tazuna/instant.{type Instant}

pub type OrderMessage {
  Placed(order: Id, lines: Bag(Line))
  PaymentDue(order: Id, amount: Int)
  Confirmed(order: Id)
  Cancelled(order: Id)
}

pub type Line {
  Line(sku: String, quantity: Int)
}

pub fn order_messages() -> Topic(OrderMessage) {
  tazuna.topic()
}

pub fn every_quantity_is_positive() -> Rule(
  fn(OrderMessage, Instant, Past) -> Bool,
) {
  tazuna.rule(fn(message: OrderMessage, _sent_at, _past) {
    case message {
      Placed(lines:, ..) ->
        bag.all(lines, satisfying: fn(line) { line.quantity > 0 })
      PaymentDue(..) | Confirmed(..) | Cancelled(..) -> True
    }
  })
}

pub fn no_payment_is_due_for_nothing() -> Rule(
  fn(OrderMessage, Instant, Past) -> Bool,
) {
  tazuna.rule(fn(message: OrderMessage, _sent_at, _past) {
    case message {
      PaymentDue(amount:, ..) -> amount > 0
      Placed(..) | Confirmed(..) | Cancelled(..) -> True
    }
  })
}

pub fn no_order_is_both_confirmed_and_cancelled() -> Rule(
  fn(OrderMessage, Instant, Past) -> Bool,
) {
  tazuna.rule(fn(message: OrderMessage, _sent_at, past) {
    case message {
      Confirmed(order:) -> !was_sent(past, Cancelled(order:))
      Cancelled(order:) -> !was_sent(past, Confirmed(order:))
      Placed(..) | PaymentDue(..) -> True
    }
  })
}

pub fn every_order_is_confirmed_or_cancelled_in_16_minutes() -> Deadline(Past) {
  tazuna.deadline(
    after: order_messages(),
    by: fn(message: OrderMessage, sent_at: Instant) {
      case message {
        Placed(..) -> Some(instant.add(sent_at, duration.minutes(16)))
        PaymentDue(..) | Confirmed(..) | Cancelled(..) -> None
      }
    },
    done: fn(placed: OrderMessage, past: Past) {
      is_confirmed_or_cancelled(past, placed.order)
    },
  )
}

pub fn is_confirmed_or_cancelled(past: Past, order: Id) -> Bool {
  was_sent(past, Confirmed(order:)) || was_sent(past, Cancelled(order:))
}

pub fn was_sent(past: Past, message: OrderMessage) -> Bool {
  bag.any(tazuna.history(past, order_messages()), satisfying: fn(sent) {
    sent.message == message
  })
}

//// Payments: charges each order at the payment gateway, and gives the money
//// of a cancelled order back.

import gleam/option.{None, Some}
import shop_spec/orders_contract.{
  type OrderMessage, Cancelled, Confirmed, PaymentDue, Placed,
}
import shop_spec/payment_gateway.{
  type Reply, type Request, Charge, Charged, Declined, Refund,
}
import shop_spec/payments_contract.{PaymentFailed, PaymentTaken}
import tazuna.{
  type Deadline, type Id, type Input, type Output, type OwnPast, type Past,
  type Rule, type Service, AtMost,
}
import tazuna/bag
import tazuna/duration
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

pub type Data {
  Data(payments: Table(Id, Payment))
}

pub type Payment {
  Charging(amount: Int)
  /// The order was cancelled while the gateway had the charge.
  Unwanted(amount: Int)
  Taken(amount: Int)
  Closed
}

pub type Event {
  ChargeAsked(order: Id, amount: Int)
  ChargeTaken(order: Id, amount: Int)
  ChargeFailed(order: Id)
  ChargeUnwanted(order: Id, amount: Int)
  RefundAsked(order: Id, amount: Int)
  Skipped(order: Id)
}

pub fn service() -> Service {
  tazuna.service(
    "payments",
    start: Data(payments: table.new()),
    apply: apply,
    inputs: [hear_orders(), hear_gateway()],
    outputs: [ask_gateway(), tell_others()],
    always: [
      no_confirmed_order_is_refunded(),
      every_charge_is_known(),
      no_charge_is_asked_long_after_a_cancellation(),
      what_was_heard_is_done(),
    ],
    deadlines: [],
    own_deadlines: [a_cancelled_order_has_its_money_back_in_7_minutes()],
  )
}

fn apply(data: Data, event: Event) -> Data {
  let set = fn(payment) {
    Data(payments: table.insert(data.payments, event.order, payment))
  }
  case event {
    ChargeAsked(amount:, ..) -> set(Charging(amount:))
    ChargeTaken(amount:, ..) -> set(Taken(amount:))
    ChargeUnwanted(amount:, ..) -> set(Unwanted(amount:))
    ChargeFailed(..) | RefundAsked(..) | Skipped(..) -> set(Closed)
  }
}

fn hear_orders() -> Input(Data, Event) {
  tazuna.on_message(
    from: orders_contract.order_messages(),
    late_by: AtMost(duration.minutes(1)),
    events: fn(data: Data, message: OrderMessage, _step) {
      case message, table.get(data.payments, message.order) {
        PaymentDue(order:, amount:), Error(Nil) -> [
          ChargeAsked(order:, amount:),
        ]
        Cancelled(order:), Error(Nil) -> [Skipped(order:)]
        Cancelled(order:), Ok(Charging(amount:)) -> [
          ChargeUnwanted(order:, amount:),
        ]
        Cancelled(order:), Ok(Taken(amount:)) -> [RefundAsked(order:, amount:)]
        Cancelled(..), Ok(Unwanted(..)) | Cancelled(..), Ok(Closed) -> []
        PaymentDue(..), Ok(_) | Placed(..), _ | Confirmed(..), _ -> []
      }
    },
  )
}

fn hear_gateway() -> Input(Data, Event) {
  tazuna.on_message(
    from: payment_gateway.gateway_replies(),
    late_by: AtMost(duration.minutes(1)),
    events: fn(data: Data, reply: Reply, _step) {
      case reply, table.get(data.payments, reply.order) {
        Charged(order:, amount:), Ok(Charging(..)) -> [
          ChargeTaken(order:, amount:),
        ]
        Charged(order:, amount:), Ok(Unwanted(..)) -> [
          RefundAsked(order:, amount:),
        ]
        Declined(order:, ..), Ok(Charging(..))
        | Declined(order:, ..), Ok(Unwanted(..))
        -> [ChargeFailed(order:)]
        _, _ -> []
      }
    },
  )
}

fn ask_gateway() -> Output(Data, Event) {
  tazuna.send(
    to: payment_gateway.gateway_requests(),
    messages: fn(event) {
      bag.from_list(case event {
        ChargeAsked(order:, amount:) -> [Charge(order:, amount:)]
        RefundAsked(order:, amount:) -> [Refund(order:, amount:)]
        ChargeTaken(..) | ChargeFailed(..) | ChargeUnwanted(..) | Skipped(..) -> []
      })
    },
    promises: [
      no_charge_is_for_nothing(),
      every_order_is_charged_once(),
    ],
  )
}

fn no_charge_is_for_nothing() -> Rule(fn(Request, Instant, Past) -> Bool) {
  tazuna.rule(fn(request: Request, _sent_at, _past) {
    case request {
      Charge(amount:, ..) -> amount > 0
      Refund(..) -> True
    }
  })
}

fn every_order_is_charged_once() -> Rule(fn(Request, Instant, Past) -> Bool) {
  tazuna.rule(fn(request: Request, _sent_at, past) {
    case request {
      Charge(order:, ..) ->
        !bag.any(
          tazuna.history(past, payment_gateway.gateway_requests()),
          satisfying: fn(sent) { sent.message.order == order },
        )
      Refund(..) -> True
    }
  })
}

fn tell_others() -> Output(Data, Event) {
  tazuna.send(
    to: payments_contract.payment_messages(),
    messages: fn(event) {
      bag.from_list(case event {
        ChargeTaken(order:, amount:) -> [PaymentTaken(order:, amount:)]
        ChargeFailed(order:) -> [PaymentFailed(order:)]
        ChargeAsked(..) | ChargeUnwanted(..) | RefundAsked(..) | Skipped(..) -> []
      })
    },
    promises: [
      payments_contract.only_what_was_due_is_taken(),
    ],
  )
}

fn no_confirmed_order_is_refunded() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(_data, past: OwnPast(Event)) {
    bag.all(
      tazuna.history(past.shared, payment_gateway.gateway_requests()),
      satisfying: fn(sent) {
        case sent.message {
          Refund(order:, ..) ->
            !orders_contract.was_sent(past.shared, Confirmed(order:))
          Charge(..) -> True
        }
      },
    )
  })
}

fn a_cancelled_order_has_its_money_back_in_7_minutes() -> Deadline(
  OwnPast(Event),
) {
  tazuna.deadline(
    after: orders_contract.order_messages(),
    by: fn(message: OrderMessage, sent_at: Instant) {
      case message {
        Cancelled(..) -> Some(instant.add(sent_at, duration.minutes(7)))
        Placed(..) | PaymentDue(..) | Confirmed(..) -> None
      }
    },
    done: fn(cancelled: OrderMessage, past: OwnPast(Event)) {
      bag.all(
        tazuna.history(past.shared, payment_gateway.gateway_replies()),
        satisfying: fn(sent) {
          case sent.message {
            Charged(order:, amount:) if order == cancelled.order ->
              payment_gateway.was_asked(past.shared, Refund(order:, amount:))
            _ -> True
          }
        },
      )
    },
  )
}

/// Everything that payments promises rests on this.
fn every_charge_is_known() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, past: OwnPast(Event)) {
    let is_cancelled = fn(order) {
      orders_contract.was_sent(past.shared, Cancelled(order:))
    }
    bag.all(
      tazuna.history(past.shared, payment_gateway.gateway_requests()),
      satisfying: fn(sent) {
        case sent.message, table.get(data.payments, sent.message.order) {
          Charge(order:, amount:), Ok(payment) ->
            orders_contract.was_sent(past.shared, PaymentDue(order:, amount:))
            && case payment {
              Charging(amount: kept) | Taken(amount: kept) -> kept == amount
              Unwanted(amount: kept) -> kept == amount && is_cancelled(order)
              Closed ->
                payment_gateway.was_asked(past.shared, Refund(order:, amount:))
                || payment_gateway.has_replied(
                  past.shared,
                  Declined(order:, amount:),
                )
            }
          Refund(order:, ..), Ok(Closed) -> is_cancelled(order)
          _, _ -> False
        }
      },
    )
  })
}

/// The deadline rests on this: payments has heard of a cancellation after a
/// minute.
fn no_charge_is_asked_long_after_a_cancellation() -> Rule(
  fn(Data, OwnPast(Event)) -> Bool,
) {
  tazuna.rule(fn(_data, past: OwnPast(Event)) {
    bag.all(
      tazuna.history(past.shared, payment_gateway.gateway_requests()),
      satisfying: fn(asked) {
        case asked.message {
          Charge(order:, ..) -> {
            let a_minute_before = instant.add(asked.at, duration.minutes(-1))
            !bag.any(
              tazuna.history(past.shared, orders_contract.order_messages()),
              satisfying: fn(sent) {
                sent.message == Cancelled(order:)
                && instant.is_before(sent.at, a_minute_before)
              },
            )
          }
          Refund(..) -> True
        }
      },
    )
  })
}

/// The deadline rests on this.
fn what_was_heard_is_done() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, past: OwnPast(Event)) {
    bag.all(
      tazuna.heard(past, orders_contract.order_messages()),
      satisfying: fn(heard) {
        case heard.message, table.get(data.payments, heard.message.order) {
          Cancelled(..), Ok(Unwanted(..)) | Cancelled(..), Ok(Closed) -> True
          Cancelled(..), _ -> False
          _, _ -> True
        }
      },
    )
    && bag.all(
      tazuna.heard(past, payment_gateway.gateway_replies()),
      satisfying: fn(heard) {
        case table.get(data.payments, heard.message.order) {
          Ok(Taken(..)) | Ok(Closed) -> True
          _ -> False
        }
      },
    )
  })
}

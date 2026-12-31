//// Payments: once inventory reserves an order, payments asks the gateway for
//// the customer's fraud score, then charges the order's total. A cancelled
//// order is voided before the charge or refunded after it. Each gateway call
//// gives up after two minutes.

import gleam/option.{type Option, None, Some}
import shop/inventory.{type Reservation, Reserved, Unavailable}
import shop/orders.{type OrderCancelled, type OrderPlaced}
import shop/payment_gateway.{
  type ChargeRefused, type ChargeReply, type RefundReply, type RiskScore,
  CardDeclined, Charge, Charged, GatewayDown, NotCharged, NotRefunded, Refund,
  RefundDone, RiskQuestion,
}
import shop/payments.{ChargeCaptured, ChargeDeclined, ChargeRefunded}
import shop/shared.{type Caller, Staff, refuse}
import tazuna.{
  type Ask, type Change, type Deadline, type Id, type Input, type Output,
  type OwnPast, type Row, type Rule, type Service, type Step, AtMost, NoLimit,
}
import tazuna/bag
import tazuna/duration
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

pub type Data {
  Data(payments: Table(Id, Payment))
}

pub type Payment {
  Payment(
    customer: String,
    amount: Int,
    state: PayState,
    transaction: Option(String),
    call_by: Instant,
  )
}

pub type PayState {
  Awaiting
  Screening
  Charging
  Captured
  Failed
  Voided
  Refunding
  Refunded
}

/// `call_by` is when the gateway call that the event makes gives up.
pub type Event {
  Ordered(order: Id, customer: String, amount: Int, at: Instant)
  ScreeningStarted(order: Id, customer: String, amount: Int, call_by: Instant)
  RiskAccepted(order: Id, amount: Int, call_by: Instant)
  RiskRejected(order: Id, score: Int)
  ChargeSucceeded(order: Id, amount: Int, transaction: String)
  ChargeFailed(order: Id, reason: String)
  PaymentVoided(order: Id)
  RefundStarted(
    order: Id,
    amount: Int,
    transaction: Option(String),
    call_by: Instant,
  )
  RefundSucceeded(order: Id, amount: Int)
  RefundFailed(order: Id)
}

pub type Refusal {
  UnknownPayment
  NotCaptured
  NotFailed
}

const riskiest: Int = 80

pub fn service() -> Service {
  tazuna.service(
    "payments",
    start: Data(payments: table.new()),
    apply: apply,
    inputs: [
      retry_payment(),
      refund_payment(),
      hear_placed(),
      hear_reservation(),
      hear_cancelled(),
      hear_score(),
      hear_charge(),
      hear_refund(),
      gateway_was_silent(),
      payment_state(),
    ],
    outputs: [tell_outcomes(), ask_score(), ask_charge(), ask_refund()],
    always: [
      every_amount_is_positive(),
      money_taken_has_a_transaction(),
      nothing_more_is_charged(),
      each_call_waits_or_is_over(),
      each_screening_goes_on_or_is_over(),
    ],
    deadlines: [],
    own_deadlines: [
      a_call_waits_no_longer_than_its_time(),
      screening_ends_within_5_minutes(),
    ],
  )
}

fn apply(data: Data, event: Event) -> Data {
  case event {
    Ordered(order:, customer:, amount:, at:) -> {
      let new =
        Payment(
          customer:,
          amount:,
          state: Awaiting,
          transaction: None,
          call_by: at,
        )
      Data(payments: table.insert(data.payments, order, new))
    }
    ScreeningStarted(order:, call_by:, ..) ->
      update(data, order, fn(p) { Payment(..p, state: Screening, call_by:) })
    RiskAccepted(order:, call_by:, ..) ->
      update(data, order, fn(p) { Payment(..p, state: Charging, call_by:) })
    RiskRejected(order:, ..) | ChargeFailed(order:, ..) ->
      update(data, order, fn(p) { Payment(..p, state: Failed) })
    ChargeSucceeded(order:, transaction:, ..) ->
      update(data, order, fn(p) {
        Payment(..p, state: Captured, transaction: Some(transaction))
      })
    PaymentVoided(order:) ->
      update(data, order, fn(p) { Payment(..p, state: Voided) })
    RefundStarted(order:, call_by:, ..) ->
      update(data, order, fn(p) { Payment(..p, state: Refunding, call_by:) })
    RefundSucceeded(order:, ..) ->
      update(data, order, fn(p) { Payment(..p, state: Refunded) })
    RefundFailed(order:) ->
      update(data, order, fn(p) { Payment(..p, state: Captured) })
  }
}

fn update(data: Data, id: Id, with: fn(Payment) -> Payment) -> Data {
  case table.get(data.payments, id) {
    Ok(p) -> Data(payments: table.insert(data.payments, id, with(p)))
    Error(Nil) -> data
  }
}

fn state_of(data: Data, id: Id) -> Option(PayState) {
  case table.get(data.payments, id) {
    Ok(p) -> Some(p.state)
    Error(Nil) -> None
  }
}

fn gives_up(step: Step) -> Instant {
  instant.add(step.now, duration.minutes(2))
}

fn screen(order: Id, p: Payment, step: Step) -> Event {
  ScreeningStarted(order, p.customer, p.amount, call_by: gives_up(step))
}

fn refund(order: Id, p: Payment, step: Step) -> Event {
  RefundStarted(order, p.amount, p.transaction, call_by: gives_up(step))
}

// Inputs

/// Staff try a failed payment again from the fraud check.
fn retry_payment() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), step) {
      use p <- table.lookup(data.payments, ask.what, or: UnknownPayment)
      use <- refuse(unless: p.state == Failed, with: NotFailed)
      Ok([screen(ask.what, p, step)])
    },
    ensures: [the_payment_is_screened()],
  )
}

fn the_payment_is_screened() -> Rule(
  fn(Change(Data), Ask(Caller, Id), Step) -> Bool,
) {
  tazuna.rule(fn(data: Change(Data), ask: Ask(Caller, Id), _step) {
    state_of(data.after, ask.what) == Some(Screening)
  })
}

fn refund_payment() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), step) {
      use p <- table.lookup(data.payments, ask.what, or: UnknownPayment)
      use <- refuse(unless: p.state == Captured, with: NotCaptured)
      Ok([refund(ask.what, p, step)])
    },
    ensures: [the_refund_runs()],
  )
}

fn the_refund_runs() -> Rule(fn(Change(Data), Ask(Caller, Id), Step) -> Bool) {
  tazuna.rule(fn(data: Change(Data), ask: Ask(Caller, Id), _step) {
    state_of(data.after, ask.what) == Some(Refunding)
  })
}

fn hear_placed() -> Input(Data, Event) {
  tazuna.on_message(
    from: orders.placed(),
    late_by: NoLimit,
    events: fn(data: Data, placed: OrderPlaced, step: Step) {
      case table.get(data.payments, placed.order) {
        Ok(_) -> []
        Error(Nil) -> [
          Ordered(placed.order, placed.customer, placed.total, at: step.now),
        ]
      }
    },
  )
}

fn hear_reservation() -> Input(Data, Event) {
  tazuna.on_message(
    from: inventory.reservations(),
    late_by: NoLimit,
    events: fn(data: Data, news: Reservation, step) {
      case news {
        Reserved(order:) ->
          case table.get(data.payments, order) {
            Ok(Payment(state: Awaiting, ..) as p) -> [screen(order, p, step)]
            _ -> []
          }
        Unavailable(..) -> []
      }
    },
  )
}

/// Refunds what was taken, and voids what was not.
fn hear_cancelled() -> Input(Data, Event) {
  tazuna.on_message(
    from: orders.cancelled(),
    late_by: NoLimit,
    events: fn(data: Data, cancelled: OrderCancelled, step) {
      let order = cancelled.order
      case table.get(data.payments, order) {
        Ok(p) ->
          case p.state {
            Captured -> [refund(order, p, step)]
            Awaiting | Screening | Charging | Failed -> [PaymentVoided(order:)]
            Voided | Refunding | Refunded -> []
          }
        Error(Nil) -> []
      }
    },
  )
}

fn hear_score() -> Input(Data, Event) {
  tazuna.on_message(
    from: payment_gateway.risk_scores(),
    late_by: NoLimit,
    events: fn(data: Data, reply: RiskScore, step) {
      let order = reply.asked.order
      case table.get(data.payments, order) {
        Ok(Payment(state: Screening, amount:, ..)) ->
          case reply.score <= riskiest {
            True -> [RiskAccepted(order:, amount:, call_by: gives_up(step))]
            False -> [RiskRejected(order:, score: reply.score)]
          }
        _ -> []
      }
    },
  )
}

fn hear_charge() -> Input(Data, Event) {
  tazuna.on_message(
    from: payment_gateway.charge_replies(),
    late_by: NoLimit,
    events: fn(data: Data, reply: ChargeReply, _step) {
      let order = reply.asked.order
      case table.get(data.payments, order), reply {
        Ok(Payment(state: Charging, amount:, ..)), Charged(transaction:, ..) -> [
          ChargeSucceeded(order:, amount:, transaction:),
        ]
        Ok(Payment(state: Charging, ..)), NotCharged(why:, ..)
        | Ok(Payment(state: Screening, ..)), NotCharged(why:, ..)
        -> [ChargeFailed(order:, reason: reason_of(why))]
        _, _ -> []
      }
    },
  )
}

fn reason_of(why: ChargeRefused) -> String {
  case why {
    CardDeclined(code:) -> "card declined: " <> code
    GatewayDown -> "gateway down"
  }
}

fn hear_refund() -> Input(Data, Event) {
  tazuna.on_message(
    from: payment_gateway.refund_replies(),
    late_by: NoLimit,
    events: fn(data: Data, reply: RefundReply, _step) {
      let order = reply.asked.order
      case table.get(data.payments, order), reply {
        Ok(Payment(state: Refunding, amount:, ..)), RefundDone(..) -> [
          RefundSucceeded(order:, amount:),
        ]
        Ok(Payment(state: Refunding, ..)), NotRefunded(..) -> [
          RefundFailed(order:),
        ]
        _, _ -> []
      }
    },
  )
}

/// A gateway call that took too long fails the step it was for.
fn gateway_was_silent() -> Input(Data, Event) {
  tazuna.on_timer(
    rows: fn(data: Data) { data.payments },
    due: fn(p: Payment) -> Option(Instant) {
      case p.state {
        Screening | Charging | Refunding -> Some(p.call_by)
        _ -> None
      }
    },
    late_by: AtMost(duration.milliseconds(0)),
    events: fn(_data, row: Row(Id, Payment), _step) {
      case row.value.state {
        Refunding -> [RefundFailed(order: row.key)]
        _ -> [ChargeFailed(order: row.key, reason: "gateway timeout")]
      }
    },
  )
}

fn payment_state() -> Input(Data, Event) {
  tazuna.on_query(
    allows: fn(ask) { ask.who == Staff },
    requires: [],
    result: fn(data: Data, ask: Ask(Caller, Id), _now) {
      state_of(data, ask.what)
    },
  )
}

// Outputs

fn tell_outcomes() -> Output(Data, Event) {
  tazuna.send(
    to: payments.outcomes(),
    messages: fn(event) {
      bag.from_list(case event {
        ChargeSucceeded(order:, amount:, ..) -> [
          ChargeCaptured(order:, amount:),
        ]
        ChargeFailed(order:, reason:) -> [ChargeDeclined(order:, reason:)]
        RefundSucceeded(order:, amount:) -> [ChargeRefunded(order:, amount:)]
        _ -> []
      })
    },
    promises: [],
  )
}

fn ask_score() -> Output(Data, Event) {
  tazuna.send(
    to: payment_gateway.risk_questions(),
    messages: fn(event) {
      bag.from_list(case event {
        ScreeningStarted(order:, customer:, amount:, ..) -> [
          RiskQuestion(order:, customer:, amount:),
        ]
        _ -> []
      })
    },
    promises: [],
  )
}

fn ask_charge() -> Output(Data, Event) {
  tazuna.send(
    to: payment_gateway.charges(),
    messages: fn(event) {
      bag.from_list(case event {
        RiskAccepted(order:, amount:, ..) -> [
          Charge(order:, amount:, currency: "JPY"),
        ]
        _ -> []
      })
    },
    promises: [],
  )
}

fn ask_refund() -> Output(Data, Event) {
  tazuna.send(
    to: payment_gateway.refunds(),
    messages: fn(event) {
      bag.from_list(case event {
        RefundStarted(order:, amount:, transaction: Some(transaction), ..) -> [
          Refund(order:, transaction:, amount:),
        ]
        _ -> []
      })
    },
    promises: [],
  )
}

// Always

fn every_amount_is_positive() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.payments, satisfying: fn(_order, p) { p.amount > 0 })
  })
}

fn money_taken_has_a_transaction() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.payments, satisfying: fn(_order, p) {
      case p.state {
        Captured | Refunding | Refunded -> p.transaction != None
        _ -> True
      }
    })
  })
}

/// Once an order is withdrawn.
fn nothing_more_is_charged() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    bag.all(own.events, satisfying: fn(event) {
      case event.message {
        PaymentVoided(order:) -> state_of(data, order) == Some(Voided)
        RefundStarted(order:, ..) ->
          case state_of(data, order) {
            Some(Captured) | Some(Refunding) | Some(Refunded) -> True
            _ -> False
          }
        _ -> True
      }
    })
  })
}

/// Until its answer, its end or its time comes, a payment waits for the call
/// it made.
fn each_call_waits_or_is_over() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    bag.all(own.events, satisfying: fn(call) {
      let waits = fn(order, state, call_by) {
        case table.get(data.payments, order) {
          Ok(p) -> p.state == state && p.call_by == call_by
          Error(Nil) -> False
        }
      }
      starts_now(call.message, call.at)
      && {
        is_over(call.message, call.at, own)
        || case call.message {
          ScreeningStarted(order:, call_by:, ..) ->
            waits(order, Screening, call_by)
          RiskAccepted(order:, call_by:, ..) -> waits(order, Charging, call_by)
          RefundStarted(order:, call_by:, ..) ->
            waits(order, Refunding, call_by)
          _ -> True
        }
      }
    })
  })
}

/// Two minutes are what a call gets.
fn starts_now(call: Event, at: Instant) -> Bool {
  case call {
    ScreeningStarted(call_by:, ..)
    | RiskAccepted(call_by:, ..)
    | RefundStarted(call_by:, ..) ->
      call_by == instant.add(at, duration.minutes(2))
    _ -> True
  }
}

/// Whether the call that the event made was answered or given up since.
fn is_over(call: Event, at: Instant, own: OwnPast(Event)) -> Bool {
  bag.any(own.events, satisfying: fn(later) {
    !instant.is_before(later.at, at)
    && case call, later.message {
      ScreeningStarted(order:, ..), RiskAccepted(order: it, ..)
      | ScreeningStarted(order:, ..), RiskRejected(order: it, ..)
      | ScreeningStarted(order:, ..), ChargeFailed(order: it, ..)
      | ScreeningStarted(order:, ..), PaymentVoided(order: it)
      | RiskAccepted(order:, ..), ChargeSucceeded(order: it, ..)
      | RiskAccepted(order:, ..), ChargeFailed(order: it, ..)
      | RiskAccepted(order:, ..), PaymentVoided(order: it)
      | RefundStarted(order:, ..), RefundSucceeded(order: it, ..)
      | RefundStarted(order:, ..), RefundFailed(order: it)
      -> it == order
      _, _ -> False
    }
  })
}

fn each_screening_goes_on_or_is_over() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    bag.all(own.events, satisfying: fn(event) {
      case event.message {
        ScreeningStarted(order:, call_by:, ..) ->
          has_an_end(order, event.at, own)
          || case table.get(data.payments, order) {
            Ok(p) ->
              p.state == Screening
              && p.call_by == call_by
              || p.state == Charging
              && !instant.is_after(
                p.call_by,
                instant.add(call_by, duration.minutes(2)),
              )
            Error(Nil) -> False
          }
        _ -> True
      }
    })
  })
}

fn has_an_end(id: Id, since: Instant, own: OwnPast(Event)) -> Bool {
  bag.any(own.events, satisfying: fn(later) {
    !instant.is_before(later.at, since)
    && case later.message {
      ChargeSucceeded(order:, ..)
      | ChargeFailed(order:, ..)
      | RiskRejected(order:, ..)
      | PaymentVoided(order:) -> order == id
      _ -> False
    }
  })
}

// Deadlines

fn a_call_waits_no_longer_than_its_time() -> Deadline(OwnPast(Event)) {
  tazuna.deadline(
    after: tazuna.own_events(),
    by: fn(event, _at) {
      case event {
        ScreeningStarted(call_by:, ..)
        | RiskAccepted(call_by:, ..)
        | RefundStarted(call_by:, ..) -> Some(call_by)
        _ -> None
      }
    },
    done: fn(event, own) {
      case event {
        ScreeningStarted(call_by:, ..)
        | RiskAccepted(call_by:, ..)
        | RefundStarted(call_by:, ..) ->
          is_over(event, instant.add(call_by, duration.minutes(-2)), own)
        _ -> True
      }
    },
  )
}

fn screening_ends_within_5_minutes() -> Deadline(OwnPast(Event)) {
  tazuna.deadline(
    after: tazuna.own_events(),
    by: fn(event, at) {
      case event {
        ScreeningStarted(..) -> Some(instant.add(at, duration.minutes(5)))
        _ -> None
      }
    },
    done: fn(event, own) {
      case event {
        ScreeningStarted(order:, call_by:, ..) ->
          has_an_end(order, instant.add(call_by, duration.minutes(-2)), own)
        _ -> True
      }
    },
  )
}

//// Payments' records, the events that write them, the rules they keep, and
//// the source `payment` that payments publishes.

import shop_spec/orders/order_events.{type OrderEvent}
import shop_spec/payments/payment_events.{type PaymentEvent}
import tazuna.{type ApplyContext, type Id, type Source}
import tazuna/table.{type Table}

pub type Status {
  Charging
  Captured(transaction: String)
  Declined
  Refunding(transaction: String)
  Refunded
  /// The gateway refused the refund; staff refund the customer by hand.
  Refused(transaction: String)
}

/// A charge for one order: the amount in cents, where it stands, and whether
/// the order was cancelled.
pub type Payment {
  Payment(amount: Int, status: Status, cancelled: Bool)
}

pub type Records {
  Records(payments: Table(Id, Payment))
}

pub type Event {
  ChargeStarted(order: Id, amount: Int)
  ChargeCaptured(order: Id, transaction: String)
  ChargeDeclined(order: Id)
  RefundStarted(order: Id, transaction: String, amount: Int)
  RefundCompleted(order: Id)
  RefundRefused(order: Id)
  OrderNews(news: OrderEvent)
}

pub fn apply(ctx: ApplyContext(Records), event: Event) -> Records {
  let records = ctx.records
  case event {
    ChargeStarted(order:, amount:) ->
      Records(payments: table.insert(
        records.payments,
        order,
        Payment(amount:, status: Charging, cancelled: False),
      ))
    ChargeCaptured(order:, transaction:) ->
      set_status(records, order, Captured(transaction:))
    ChargeDeclined(order:) -> set_status(records, order, Declined)
    RefundStarted(order:, transaction:, ..) ->
      set_status(records, order, Refunding(transaction:))
    RefundCompleted(order:) -> set_status(records, order, Refunded)
    RefundRefused(order:) ->
      update(records, order, fn(payment) {
        case payment.status {
          Refunding(transaction:) ->
            Payment(..payment, status: Refused(transaction:))
          _ -> payment
        }
      })
    OrderNews(news: order_events.OrderCancelled(order:)) ->
      update(records, order, fn(payment) { Payment(..payment, cancelled: True) })
    OrderNews(..) -> records
  }
}

fn set_status(records: Records, order: Id, status: Status) -> Records {
  update(records, order, fn(payment) { Payment(..payment, status:) })
}

fn update(
  records: Records,
  order: Id,
  change: fn(Payment) -> Payment,
) -> Records {
  case table.get(records.payments, order) {
    Ok(found) ->
      Records(payments: table.insert(records.payments, order, change(found)))
    Error(Nil) -> records
  }
}

pub fn invariants() -> List(tazuna.Rule(Records)) {
  [
    tazuna.rule("every amount is positive", fn(records: Records) {
      table.all(records.payments, satisfying: fn(_order, found) {
        found.amount > 0
      })
    }),
    tazuna.rule("no cancelled order keeps its money", fn(records: Records) {
      table.all(records.payments, satisfying: fn(_order, found) {
        case found {
          Payment(status: Captured(..), cancelled: True, ..) -> False
          _ -> True
        }
      })
    }),
  ]
}

/// The source `payment`. Its type names the records as its owner, so only
/// payments declares it.
pub fn payment_events() -> Source(Records, PaymentEvent) {
  tazuna.source(name: "payment")
}

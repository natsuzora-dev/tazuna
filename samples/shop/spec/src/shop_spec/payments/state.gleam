import gleam/option.{None, Some}
import shop_spec/events.{type OrderEvent}
import tazuna.{type ApplyContext, type Id}
import tazuna/table.{type Table}

pub type Status {
  Charging
  Captured(transaction: String)
  Declined
  Refunding(transaction: String)
  Refunded
  /// The gateway refused the refund; staff refund the customer by hand.
  RefundRefused(transaction: String)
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
  RefundDone(order: Id)
  RefundFailed(order: Id)
  OrderNews(news: OrderEvent)
}

pub fn apply(ctx: ApplyContext(Records), event: Event) -> Records {
  let records = ctx.records
  case event {
    ChargeStarted(order, amount) ->
      Records(payments: table.insert(
        records.payments,
        order,
        Payment(amount: amount, status: Charging, cancelled: False),
      ))
    ChargeCaptured(order, transaction) ->
      set_status(records, order, Captured(transaction))
    ChargeDeclined(order) -> set_status(records, order, Declined)
    RefundStarted(order, transaction, _amount) ->
      set_status(records, order, Refunding(transaction))
    RefundDone(order) -> set_status(records, order, Refunded)
    RefundFailed(order) ->
      update(records, order, fn(payment) {
        case payment.status {
          Refunding(transaction) ->
            Payment(..payment, status: RefundRefused(transaction))
          _ -> payment
        }
      })
    OrderNews(events.OrderCancelled(order)) ->
      update(records, order, fn(payment) { Payment(..payment, cancelled: True) })
    OrderNews(_) -> records
  }
}

fn set_status(records: Records, id: Id, status: Status) -> Records {
  update(records, id, fn(payment) { Payment(..payment, status: status) })
}

fn update(records: Records, id: Id, change: fn(Payment) -> Payment) -> Records {
  case table.get(records.payments, id) {
    Ok(payment) ->
      Records(payments: table.insert(records.payments, id, change(payment)))
    Error(Nil) -> records
  }
}

pub fn invariants(records: Records) -> tazuna.Rules {
  [
    #(
      "every amount is positive",
      table.all(records.payments, satisfying: fn(_id, payment) {
        payment.amount > 0
      }),
    ),
    #(
      "no cancelled order keeps its money",
      table.all(records.payments, satisfying: fn(_id, payment) {
        case payment {
          Payment(status: Captured(_), cancelled: True, ..) -> False
          _ -> True
        }
      }),
    ),
  ]
}

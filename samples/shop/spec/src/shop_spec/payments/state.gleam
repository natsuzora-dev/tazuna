//// The events that write payments' records, and the rules the records keep.

import shop_spec/orders.{type OrderEvent}
import shop_spec/payments.{type Payment, type Records, type Status}
import tazuna.{type ApplyContext, type Id}
import tazuna/table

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
      payments.Records(payments: table.insert(
        records.payments,
        order,
        payments.Payment(amount:, status: payments.Charging, cancelled: False),
      ))
    ChargeCaptured(order:, transaction:) ->
      set_status(records, order, payments.Captured(transaction:))
    ChargeDeclined(order:) -> set_status(records, order, payments.Declined)
    RefundStarted(order:, transaction:, ..) ->
      set_status(records, order, payments.Refunding(transaction:))
    RefundCompleted(order:) -> set_status(records, order, payments.Refunded)
    RefundRefused(order:) ->
      update(records, order, fn(payment) {
        case payment.status {
          payments.Refunding(transaction:) ->
            payments.Payment(..payment, status: payments.Refused(transaction:))
          _ -> payment
        }
      })
    OrderNews(news: orders.OrderWithdrawn(order:)) ->
      update(records, order, fn(payment) {
        payments.Payment(..payment, cancelled: True)
      })
    OrderNews(..) -> records
  }
}

fn set_status(records: Records, order: Id, status: Status) -> Records {
  update(records, order, fn(payment) { payments.Payment(..payment, status:) })
}

fn update(
  records: Records,
  order: Id,
  change: fn(Payment) -> Payment,
) -> Records {
  case table.get(records.payments, order) {
    Ok(found) ->
      payments.Records(payments: table.insert(
        records.payments,
        order,
        change(found),
      ))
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
          payments.Payment(status: payments.Captured(..), cancelled: True, ..) ->
            False
          _ -> True
        }
      })
    }),
  ]
}

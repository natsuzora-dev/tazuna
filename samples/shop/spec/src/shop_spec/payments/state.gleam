//// The events that write payments' data, and the rules the data keep.

import shop_spec/orders
import shop_spec/payments
import tazuna
import tazuna/table

pub type Event {
  ChargeStarted(order: tazuna.Id, amount: Int)
  ChargeCaptured(order: tazuna.Id, transaction: String)
  ChargeDeclined(order: tazuna.Id)
  RefundStarted(order: tazuna.Id, transaction: String, amount: Int)
  RefundCompleted(order: tazuna.Id)
  RefundRefused(order: tazuna.Id)
  OrderNews(news: orders.OrderEvent)
}

pub fn apply(
  ctx: tazuna.ApplyContext(payments.Data),
  event: Event,
) -> payments.Data {
  let data = ctx.data
  case event {
    ChargeStarted(order:, amount:) ->
      payments.Data(payments: table.insert(
        data.payments,
        order,
        payments.Payment(amount:, status: payments.Charging, cancelled: False),
      ))
    ChargeCaptured(order:, transaction:) ->
      set_status(data, order, payments.Captured(transaction:))
    ChargeDeclined(order:) -> set_status(data, order, payments.Declined)
    RefundStarted(order:, transaction:, ..) ->
      set_status(data, order, payments.Refunding(transaction:))
    RefundCompleted(order:) -> set_status(data, order, payments.Refunded)
    RefundRefused(order:) ->
      update(data, order, fn(payment) {
        case payment.status {
          payments.Refunding(transaction:) ->
            payments.Payment(..payment, status: payments.Refused(transaction:))
          _ -> payment
        }
      })
    OrderNews(news: orders.OrderWithdrawn(order:)) ->
      update(data, order, fn(payment) {
        payments.Payment(..payment, cancelled: True)
      })
    OrderNews(..) -> data
  }
}

fn set_status(
  data: payments.Data,
  order: tazuna.Id,
  status: payments.Status,
) -> payments.Data {
  update(data, order, fn(payment) { payments.Payment(..payment, status:) })
}

fn update(
  data: payments.Data,
  order: tazuna.Id,
  change: fn(payments.Payment) -> payments.Payment,
) -> payments.Data {
  case table.get(data.payments, order) {
    Ok(found) ->
      payments.Data(payments: table.insert(data.payments, order, change(found)))
    Error(Nil) -> data
  }
}

pub fn invariants() -> List(tazuna.Rule(payments.Data)) {
  [
    tazuna.rule("every amount is positive", fn(data: payments.Data) {
      table.all(data.payments, satisfying: fn(_order, found) {
        found.amount > 0
      })
    }),
    tazuna.rule("no cancelled order keeps its money", fn(data: payments.Data) {
      table.all(data.payments, satisfying: fn(_order, found) {
        case found {
          payments.Payment(status: payments.Captured(..), cancelled: True, ..) ->
            False
          _ -> True
        }
      })
    }),
  ]
}

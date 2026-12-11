//// The events that write orders' records, and the rules the records keep.

import shop_spec/inventory
import shop_spec/orders
import shop_spec/payments
import tazuna
import tazuna/bag
import tazuna/duration
import tazuna/instant
import tazuna/table

pub type Event {
  PriceSet(sku: String, price: Int)
  OrderPlaced(
    order: tazuna.Id,
    email: String,
    lines: bag.Bag(orders.Line),
    total: Int,
  )
  PaymentRequested(order: tazuna.Id, amount: Int)
  OrderConfirmed(order: tazuna.Id)
  OrderCancelled(order: tazuna.Id, reason: orders.Reason)
  StockNews(news: inventory.StockEvent)
  PaymentNews(news: payments.PaymentEvent)
}

pub fn apply(
  ctx: tazuna.ApplyContext(orders.Records),
  event: Event,
) -> orders.Records {
  let records = ctx.records
  case event {
    PriceSet(sku:, price:) ->
      orders.Records(
        ..records,
        prices: table.insert(records.prices, sku, price),
      )
    OrderPlaced(order:, email:, lines:, total:) ->
      orders.Records(
        ..records,
        orders: table.insert(
          records.orders,
          order,
          orders.Order(
            email:,
            lines:,
            total:,
            status: orders.AwaitingStock,
            pay_by: instant.add(ctx.now, time_to_pay()),
          ),
        ),
      )
    PaymentRequested(order:, ..) ->
      set_status(records, order, orders.AwaitingPayment)
    OrderConfirmed(order:) -> set_status(records, order, orders.Confirmed)
    OrderCancelled(order:, reason:) ->
      set_status(records, order, orders.Cancelled(reason:))
    StockNews(..) | PaymentNews(..) -> records
  }
}

pub fn time_to_pay() -> duration.Duration {
  duration.minutes(15)
}

fn set_status(
  records: orders.Records,
  order: tazuna.Id,
  status: orders.Status,
) -> orders.Records {
  case table.get(records.orders, order) {
    Ok(found) ->
      orders.Records(
        ..records,
        orders: table.insert(
          records.orders,
          order,
          orders.Order(..found, status:),
        ),
      )
    Error(Nil) -> records
  }
}

pub fn is_open(status: orders.Status) -> Bool {
  case status {
    orders.AwaitingStock | orders.AwaitingPayment -> True
    orders.Confirmed | orders.Cancelled(..) -> False
  }
}

pub fn invariants() -> List(tazuna.Rule(orders.Records)) {
  [
    tazuna.rule("every price is positive", fn(records: orders.Records) {
      table.all(records.prices, satisfying: fn(_sku, price) { price > 0 })
    }),
    tazuna.rule("every total is positive", fn(records: orders.Records) {
      table.all(records.orders, satisfying: fn(_order, found) {
        found.total > 0
      })
    }),
  ]
}

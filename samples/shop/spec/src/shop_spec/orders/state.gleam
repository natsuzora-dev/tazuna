//// The events that write orders' data, and the rules the data keep.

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
  ctx: tazuna.ApplyContext(orders.Data),
  event: Event,
) -> orders.Data {
  let data = ctx.data
  case event {
    PriceSet(sku:, price:) ->
      orders.Data(..data, prices: table.insert(data.prices, sku, price))
    OrderPlaced(order:, email:, lines:, total:) ->
      orders.Data(
        ..data,
        orders: table.insert(
          data.orders,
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
      set_status(data, order, orders.AwaitingPayment)
    OrderConfirmed(order:) -> set_status(data, order, orders.Confirmed)
    OrderCancelled(order:, reason:) ->
      set_status(data, order, orders.Cancelled(reason:))
    StockNews(..) | PaymentNews(..) -> data
  }
}

pub fn time_to_pay() -> duration.Duration {
  duration.minutes(15)
}

fn set_status(
  data: orders.Data,
  order: tazuna.Id,
  status: orders.Status,
) -> orders.Data {
  case table.get(data.orders, order) {
    Ok(found) ->
      orders.Data(
        ..data,
        orders: table.insert(data.orders, order, orders.Order(..found, status:)),
      )
    Error(Nil) -> data
  }
}

pub fn is_open(status: orders.Status) -> Bool {
  case status {
    orders.AwaitingStock | orders.AwaitingPayment -> True
    orders.Confirmed | orders.Cancelled(..) -> False
  }
}

pub fn invariants() -> List(tazuna.Rule(orders.Data)) {
  [
    tazuna.rule("every_price_is_positive", fn(data: orders.Data) {
      table.all(data.prices, satisfying: fn(_sku, price) { price > 0 })
    }),
    tazuna.rule("every_total_is_positive", fn(data: orders.Data) {
      table.all(data.orders, satisfying: fn(_order, found) { found.total > 0 })
    }),
  ]
}

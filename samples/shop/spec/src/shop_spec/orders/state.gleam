//// The events that write orders' records, and the rules the records keep.

import shop_spec/inventory.{type StockEvent}
import shop_spec/orders.{
  type Line, type Reason, type Records, type Status, AwaitingPayment,
  AwaitingStock, Cancelled, Confirmed, Order, Records,
}
import shop_spec/payments.{type PaymentEvent}
import tazuna.{type ApplyContext, type Id}
import tazuna/bag.{type Bag}
import tazuna/duration.{type Duration}
import tazuna/instant
import tazuna/table

pub type Event {
  PriceSet(sku: String, price: Int)
  OrderPlaced(order: Id, email: String, lines: Bag(Line), total: Int)
  PaymentRequested(order: Id, amount: Int)
  OrderConfirmed(order: Id)
  OrderCancelled(order: Id, reason: Reason)
  StockNews(news: StockEvent)
  PaymentNews(news: PaymentEvent)
}

pub fn apply(ctx: ApplyContext(Records), event: Event) -> Records {
  let records = ctx.records
  case event {
    PriceSet(sku:, price:) ->
      Records(..records, prices: table.insert(records.prices, sku, price))
    OrderPlaced(order:, email:, lines:, total:) ->
      Records(
        ..records,
        orders: table.insert(
          records.orders,
          order,
          Order(
            email:,
            lines:,
            total:,
            status: AwaitingStock,
            pay_by: instant.add(ctx.now, time_to_pay()),
          ),
        ),
      )
    PaymentRequested(order:, ..) -> set_status(records, order, AwaitingPayment)
    OrderConfirmed(order:) -> set_status(records, order, Confirmed)
    OrderCancelled(order:, reason:) ->
      set_status(records, order, Cancelled(reason:))
    StockNews(..) | PaymentNews(..) -> records
  }
}

pub fn time_to_pay() -> Duration {
  duration.minutes(15)
}

fn set_status(records: Records, order: Id, status: Status) -> Records {
  case table.get(records.orders, order) {
    Ok(found) ->
      Records(
        ..records,
        orders: table.insert(records.orders, order, Order(..found, status:)),
      )
    Error(Nil) -> records
  }
}

pub fn is_open(status: Status) -> Bool {
  case status {
    AwaitingStock | AwaitingPayment -> True
    Confirmed | Cancelled(..) -> False
  }
}

pub fn invariants() -> List(tazuna.Rule(Records)) {
  [
    tazuna.rule("every price is positive", fn(records: Records) {
      table.all(records.prices, satisfying: fn(_sku, price) { price > 0 })
    }),
    tazuna.rule("every total is positive", fn(records: Records) {
      table.all(records.orders, satisfying: fn(_order, found) {
        found.total > 0
      })
    }),
  ]
}

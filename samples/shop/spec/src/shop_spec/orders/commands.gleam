//// Orders' commands, with the inputs they take and the rejections they give.

import shop_spec/caller
import shop_spec/orders
import shop_spec/orders/state
import tazuna
import tazuna/bag
import tazuna/table

pub type Rejection {
  NoSuchProduct
  NoSuchOrder
  NotOpen
  NotAwaitingStock
  NotAwaitingPayment
}

pub type NewPrice {
  NewPrice(sku: String, price: Int)
}

/// The app parses `email` as an address at its boundary and refuses a
/// request that does not parse, so the spec sees only parsed addresses.
pub type NewOrder {
  NewOrder(email: String, lines: bag.Bag(orders.Line))
}

pub type Cancellation {
  Cancellation(order: tazuna.Id, reason: orders.ShopReason)
}

pub fn set_price() -> tazuna.Command(
  orders.Records,
  state.Event,
  caller.Caller,
  NewPrice,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "set price",
    callers: tazuna.outside(caller.Staff, []),
    accepts: [
      tazuna.rule("sku is not empty", fn(input: NewPrice) { input.sku != "" }),
      tazuna.rule("price is positive", fn(input: NewPrice) { input.price > 0 }),
    ],
    decide: fn(
      ctx: tazuna.CommandContext(orders.Records, caller.Caller, NewPrice),
    ) {
      Ok([state.PriceSet(sku: ctx.input.sku, price: ctx.input.price)])
    },
    ensures: [],
  )
}

pub fn place_order() -> tazuna.Command(
  orders.Records,
  state.Event,
  caller.Caller,
  NewOrder,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "place order",
    callers: tazuna.outside(caller.Customer, []),
    accepts: [
      tazuna.rule("an order has a line", fn(input: NewOrder) {
        bag.size(input.lines) >= 1
      }),
      tazuna.rule("each quantity is 1 to 10", fn(input: NewOrder) {
        bag.all(input.lines, satisfying: fn(line) {
          line.quantity >= 1 && line.quantity <= 10
        })
      }),
    ],
    decide: fn(
      ctx: tazuna.CommandContext(orders.Records, caller.Caller, NewOrder),
    ) {
      let prices = ctx.records.prices
      use <- tazuna.require(
        bag.all(ctx.input.lines, satisfying: fn(line) {
          table.get(prices, line.sku) != Error(Nil)
        }),
        or: NoSuchProduct,
      )
      let total =
        bag.sum(ctx.input.lines, of: fn(line) {
          line.quantity * price_of(prices, line.sku)
        })
      Ok([
        state.OrderPlaced(
          order: new_order(ctx.fresh),
          email: ctx.input.email,
          lines: ctx.input.lines,
          total:,
        ),
      ])
    },
    ensures: [
      tazuna.rule(
        "the new order waits for stock",
        fn(after: tazuna.After(orders.Records, caller.Caller, NewOrder)) {
          case table.get(after.records.orders, new_order(after.ctx.fresh)) {
            Ok(found) -> found.status == orders.AwaitingStock
            Error(Nil) -> False
          }
        },
      ),
    ],
  )
}

/// The order a run of `place order` makes, from its source of new ids.
pub fn new_order(fresh: tazuna.Fresh) -> tazuna.Id {
  tazuna.fresh(fresh, "order")
}

fn price_of(prices: table.Table(String, Int), sku: String) -> Int {
  case table.get(prices, sku) {
    Ok(price) -> price
    Error(Nil) -> 0
  }
}

pub fn cancel_order() -> tazuna.Command(
  orders.Records,
  state.Event,
  caller.Caller,
  tazuna.Id,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "cancel order",
    callers: tazuna.outside(caller.Customer, []),
    accepts: [],
    decide: fn(
      ctx: tazuna.CommandContext(orders.Records, caller.Caller, tazuna.Id),
    ) {
      use found <- table.lookup(ctx.records.orders, ctx.input, or: NoSuchOrder)
      use <- tazuna.require(state.is_open(found.status), or: NotOpen)
      Ok([state.OrderCancelled(order: ctx.input, reason: orders.ByCustomer)])
    },
    ensures: [],
  )
}

pub fn request_payment() -> tazuna.Command(
  orders.Records,
  state.Event,
  caller.Caller,
  tazuna.Id,
  Rejection,
  tazuna.Sendable,
) {
  tazuna.command(
    name: "request payment",
    callers: tazuna.own(),
    accepts: [],
    decide: fn(
      ctx: tazuna.CommandContext(orders.Records, caller.Caller, tazuna.Id),
    ) {
      use found <- table.lookup(ctx.records.orders, ctx.input, or: NoSuchOrder)
      use <- tazuna.require(
        found.status == orders.AwaitingStock,
        or: NotAwaitingStock,
      )
      Ok([state.PaymentRequested(order: ctx.input, amount: found.total)])
    },
    ensures: [],
  )
}

pub fn confirm_order() -> tazuna.Command(
  orders.Records,
  state.Event,
  caller.Caller,
  tazuna.Id,
  Rejection,
  tazuna.Sendable,
) {
  tazuna.command(
    name: "confirm order",
    callers: tazuna.own(),
    accepts: [],
    decide: fn(
      ctx: tazuna.CommandContext(orders.Records, caller.Caller, tazuna.Id),
    ) {
      use found <- table.lookup(ctx.records.orders, ctx.input, or: NoSuchOrder)
      use <- tazuna.require(
        found.status == orders.AwaitingPayment,
        or: NotAwaitingPayment,
      )
      Ok([state.OrderConfirmed(order: ctx.input)])
    },
    ensures: [],
  )
}

pub fn cancel_order_for_reason() -> tazuna.Command(
  orders.Records,
  state.Event,
  caller.Caller,
  Cancellation,
  Rejection,
  tazuna.Sendable,
) {
  tazuna.command(
    name: "cancel order for reason",
    callers: tazuna.own(),
    accepts: [],
    decide: fn(
      ctx: tazuna.CommandContext(orders.Records, caller.Caller, Cancellation),
    ) {
      let order = ctx.input.order
      use found <- table.lookup(ctx.records.orders, order, or: NoSuchOrder)
      use <- tazuna.require(state.is_open(found.status), or: NotOpen)
      Ok([
        state.OrderCancelled(
          order:,
          reason: orders.ByShop(reason: ctx.input.reason),
        ),
      ])
    },
    ensures: [],
  )
}

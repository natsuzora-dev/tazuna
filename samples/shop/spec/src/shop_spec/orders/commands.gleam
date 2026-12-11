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
  orders.Data,
  state.Event,
  caller.Caller,
  NewPrice,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Staff, []),
    validates: [
      tazuna.rule("sku is not empty", fn(payload: NewPrice) {
        payload.sku != ""
      }),
      tazuna.rule("price is positive", fn(payload: NewPrice) {
        payload.price > 0
      }),
    ],
    decide: fn(ctx: tazuna.CommandContext(orders.Data, caller.Caller, NewPrice)) {
      Ok([state.PriceSet(sku: ctx.payload.sku, price: ctx.payload.price)])
    },
    ensures: [],
  )
}

pub fn place_order() -> tazuna.Command(
  orders.Data,
  state.Event,
  caller.Caller,
  NewOrder,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Customer, []),
    validates: [
      tazuna.rule("an order has a line", fn(payload: NewOrder) {
        bag.size(payload.lines) >= 1
      }),
      tazuna.rule("each quantity is 1 to 10", fn(payload: NewOrder) {
        bag.all(payload.lines, satisfying: fn(line) {
          line.quantity >= 1 && line.quantity <= 10
        })
      }),
    ],
    decide: fn(ctx: tazuna.CommandContext(orders.Data, caller.Caller, NewOrder)) {
      let prices = ctx.data.prices
      use <- tazuna.require(
        bag.all(ctx.payload.lines, satisfying: fn(line) {
          table.get(prices, line.sku) != Error(Nil)
        }),
        or: NoSuchProduct,
      )
      let total =
        bag.sum(ctx.payload.lines, of: fn(line) {
          line.quantity * price_of(prices, line.sku)
        })
      Ok([
        state.OrderPlaced(
          order: new_order(ctx.fresh),
          email: ctx.payload.email,
          lines: ctx.payload.lines,
          total:,
        ),
      ])
    },
    ensures: [
      tazuna.rule(
        "the new order waits for stock",
        fn(after: tazuna.After(orders.Data, caller.Caller, NewOrder)) {
          case table.get(after.data.orders, new_order(after.ctx.fresh)) {
            Ok(found) -> found.status == orders.AwaitingStock
            Error(Nil) -> False
          }
        },
      ),
    ],
  )
}

/// The order a run of `place_order` makes, from its source of new ids.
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
  orders.Data,
  state.Event,
  caller.Caller,
  tazuna.Id,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Customer, []),
    validates: [],
    decide: fn(
      ctx: tazuna.CommandContext(orders.Data, caller.Caller, tazuna.Id),
    ) {
      use found <- table.lookup(ctx.data.orders, ctx.payload, or: NoSuchOrder)
      use <- tazuna.require(state.is_open(found.status), or: NotOpen)
      Ok([state.OrderCancelled(order: ctx.payload, reason: orders.ByCustomer)])
    },
    ensures: [],
  )
}

pub fn request_payment() -> tazuna.Command(
  orders.Data,
  state.Event,
  caller.Caller,
  tazuna.Id,
  Rejection,
  tazuna.OwnAllowed,
) {
  tazuna.command(
    callers: tazuna.own(),
    validates: [],
    decide: fn(
      ctx: tazuna.CommandContext(orders.Data, caller.Caller, tazuna.Id),
    ) {
      use found <- table.lookup(ctx.data.orders, ctx.payload, or: NoSuchOrder)
      use <- tazuna.require(
        found.status == orders.AwaitingStock,
        or: NotAwaitingStock,
      )
      Ok([state.PaymentRequested(order: ctx.payload, amount: found.total)])
    },
    ensures: [],
  )
}

pub fn confirm_order() -> tazuna.Command(
  orders.Data,
  state.Event,
  caller.Caller,
  tazuna.Id,
  Rejection,
  tazuna.OwnAllowed,
) {
  tazuna.command(
    callers: tazuna.own(),
    validates: [],
    decide: fn(
      ctx: tazuna.CommandContext(orders.Data, caller.Caller, tazuna.Id),
    ) {
      use found <- table.lookup(ctx.data.orders, ctx.payload, or: NoSuchOrder)
      use <- tazuna.require(
        found.status == orders.AwaitingPayment,
        or: NotAwaitingPayment,
      )
      Ok([state.OrderConfirmed(order: ctx.payload)])
    },
    ensures: [],
  )
}

pub fn cancel_order_for_reason() -> tazuna.Command(
  orders.Data,
  state.Event,
  caller.Caller,
  Cancellation,
  Rejection,
  tazuna.OwnAllowed,
) {
  tazuna.command(
    callers: tazuna.own(),
    validates: [],
    decide: fn(
      ctx: tazuna.CommandContext(orders.Data, caller.Caller, Cancellation),
    ) {
      let order = ctx.payload.order
      use found <- table.lookup(ctx.data.orders, order, or: NoSuchOrder)
      use <- tazuna.require(state.is_open(found.status), or: NotOpen)
      Ok([
        state.OrderCancelled(
          order:,
          reason: orders.ByShop(reason: ctx.payload.reason),
        ),
      ])
    },
    ensures: [],
  )
}

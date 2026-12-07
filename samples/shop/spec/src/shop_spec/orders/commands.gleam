//// Orders' commands, with the inputs they take and the rejections they give.

import shop_spec/caller.{type Caller}
import shop_spec/orders/order_events.{type Line}
import shop_spec/orders/state.{type Event, type Records, type ShopReason}
import tazuna.{
  type Command, type CommandContext, type Fresh, type Id, type Never,
  type OutsideOnly, type Sendable,
}
import tazuna/bag.{type Bag}
import tazuna/table.{type Table}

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
  NewOrder(email: String, lines: Bag(Line))
}

pub type Cancellation {
  Cancellation(order: Id, reason: ShopReason)
}

pub fn set_price() -> Command(
  Records,
  Event,
  Caller,
  NewPrice,
  Never,
  OutsideOnly,
) {
  tazuna.command(
    name: "set price",
    callers: tazuna.outside(caller.Staff, []),
    accepts: fn(input: NewPrice) {
      [
        #("sku is not empty", input.sku != ""),
        #("price is positive", input.price > 0),
      ]
    },
    decide: fn(ctx: CommandContext(Records, Caller, NewPrice)) {
      Ok([state.PriceSet(sku: ctx.input.sku, price: ctx.input.price)])
    },
    ensures: fn(_ctx: CommandContext(Records, Caller, NewPrice), _after) { [] },
  )
}

pub fn place_order() -> Command(
  Records,
  Event,
  Caller,
  NewOrder,
  Rejection,
  OutsideOnly,
) {
  tazuna.command(
    name: "place order",
    callers: tazuna.outside(caller.Customer, []),
    accepts: fn(input: NewOrder) {
      [
        #("an order has a line", bag.size(input.lines) >= 1),
        #(
          "each quantity is 1 to 10",
          bag.all(input.lines, satisfying: fn(line) {
            line.quantity >= 1 && line.quantity <= 10
          }),
        ),
      ]
    },
    decide: fn(ctx: CommandContext(Records, Caller, NewOrder)) {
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
    ensures: fn(ctx: CommandContext(Records, Caller, NewOrder), after: Records) {
      [
        #(
          "the new order waits for stock",
          case table.get(after.orders, new_order(ctx.fresh)) {
            Ok(found) -> found.status == state.AwaitingStock
            Error(Nil) -> False
          },
        ),
      ]
    },
  )
}

/// The order a run of `place order` makes, from its source of new ids.
pub fn new_order(fresh: Fresh) -> Id {
  tazuna.fresh(fresh, "order")
}

fn price_of(prices: Table(String, Int), sku: String) -> Int {
  case table.get(prices, sku) {
    Ok(price) -> price
    Error(Nil) -> 0
  }
}

pub fn cancel_order() -> Command(
  Records,
  Event,
  Caller,
  Id,
  Rejection,
  OutsideOnly,
) {
  tazuna.command(
    name: "cancel order",
    callers: tazuna.outside(caller.Customer, []),
    accepts: fn(_order) { [] },
    decide: fn(ctx: CommandContext(Records, Caller, Id)) {
      use found <- table.lookup(ctx.records.orders, ctx.input, or: NoSuchOrder)
      use <- tazuna.require(state.is_open(found.status), or: NotOpen)
      Ok([state.OrderCancelled(order: ctx.input, reason: state.ByCustomer)])
    },
    ensures: fn(_ctx: CommandContext(Records, Caller, Id), _after) { [] },
  )
}

pub fn request_payment() -> Command(
  Records,
  Event,
  Caller,
  Id,
  Rejection,
  Sendable,
) {
  tazuna.command(
    name: "request payment",
    callers: tazuna.own(),
    accepts: fn(_order) { [] },
    decide: fn(ctx: CommandContext(Records, Caller, Id)) {
      use found <- table.lookup(ctx.records.orders, ctx.input, or: NoSuchOrder)
      use <- tazuna.require(
        found.status == state.AwaitingStock,
        or: NotAwaitingStock,
      )
      Ok([state.PaymentRequested(order: ctx.input, amount: found.total)])
    },
    ensures: fn(_ctx: CommandContext(Records, Caller, Id), _after) { [] },
  )
}

pub fn confirm_order() -> Command(
  Records,
  Event,
  Caller,
  Id,
  Rejection,
  Sendable,
) {
  tazuna.command(
    name: "confirm order",
    callers: tazuna.own(),
    accepts: fn(_order) { [] },
    decide: fn(ctx: CommandContext(Records, Caller, Id)) {
      use found <- table.lookup(ctx.records.orders, ctx.input, or: NoSuchOrder)
      use <- tazuna.require(
        found.status == state.AwaitingPayment,
        or: NotAwaitingPayment,
      )
      Ok([state.OrderConfirmed(order: ctx.input)])
    },
    ensures: fn(_ctx: CommandContext(Records, Caller, Id), _after) { [] },
  )
}

pub fn cancel_order_for_reason() -> Command(
  Records,
  Event,
  Caller,
  Cancellation,
  Rejection,
  Sendable,
) {
  tazuna.command(
    name: "cancel order for reason",
    callers: tazuna.own(),
    accepts: fn(_input) { [] },
    decide: fn(ctx: CommandContext(Records, Caller, Cancellation)) {
      let order = ctx.input.order
      use found <- table.lookup(ctx.records.orders, order, or: NoSuchOrder)
      use <- tazuna.require(state.is_open(found.status), or: NotOpen)
      Ok([
        state.OrderCancelled(
          order:,
          reason: state.ByShop(reason: ctx.input.reason),
        ),
      ])
    },
    ensures: fn(_ctx: CommandContext(Records, Caller, Cancellation), _after) {
      []
    },
  )
}

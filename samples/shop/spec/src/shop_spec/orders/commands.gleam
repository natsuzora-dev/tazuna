import gleam/option.{type Option, None, Some}
import shop_spec/caller.{type Caller, Customer, Staff}
import shop_spec/events.{type Line}
import shop_spec/orders/state.{
  type Reason, type Records, type Status, AwaitingPayment, AwaitingStock,
  ByCustomer, OrderCancelled, OrderConfirmed, OrderPlaced, PaymentDue, PriceSet,
}
import tazuna.{type CommandContext, type Id, type QueryContext}
import tazuna/bag.{type Bag}
import tazuna/table.{type Table}

pub type Rejection {
  UnknownProduct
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
  Cancellation(order: Id, reason: Reason)
}

pub fn set_price() -> tazuna.Command(
  Records,
  state.Event,
  Caller,
  NewPrice,
  Rejection,
) {
  tazuna.command(
    name: "set price",
    callers: [tazuna.Outside(Staff)],
    accepts: fn(input: NewPrice) {
      [
        #("sku is not empty", input.sku != ""),
        #("price is positive", input.price > 0),
      ]
    },
    decide: fn(ctx) { Ok([PriceSet(ctx.input.sku, ctx.input.price)]) },
    ensures: fn(_ctx, _after) { [] },
  )
}

pub fn place_order() -> tazuna.Command(
  Records,
  state.Event,
  Caller,
  NewOrder,
  Rejection,
) {
  tazuna.command(
    name: "place order",
    callers: [tazuna.Outside(Customer)],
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
          table.get(prices, line.sku) != None
        }),
        or: UnknownProduct,
      )
      let total =
        bag.sum(ctx.input.lines, of: fn(line) {
          line.quantity * price_of(prices, line.sku)
        })
      Ok([
        OrderPlaced(
          order: tazuna.fresh(ctx.fresh, 0),
          email: ctx.input.email,
          lines: ctx.input.lines,
          total: total,
        ),
      ])
    },
    ensures: fn(ctx, after) {
      [
        #(
          "the new order waits for stock",
          case table.get(after.orders, tazuna.fresh(ctx.fresh, 0)) {
            Some(order) -> order.status == AwaitingStock
            None -> False
          },
        ),
      ]
    },
  )
}

fn price_of(prices: Table(String, Int), sku: String) -> Int {
  case table.get(prices, sku) {
    Some(price) -> price
    None -> 0
  }
}

pub fn cancel_order() -> tazuna.Command(
  Records,
  state.Event,
  Caller,
  Id,
  Rejection,
) {
  tazuna.command(
    name: "cancel order",
    callers: [tazuna.Outside(Customer)],
    accepts: fn(_id) { [] },
    decide: fn(ctx: CommandContext(Records, Caller, Id)) {
      use order <- table.lookup(ctx.records.orders, ctx.input, or: NoSuchOrder)
      use <- tazuna.require(state.is_open(order.status), or: NotOpen)
      Ok([OrderCancelled(ctx.input, ByCustomer)])
    },
    ensures: fn(_ctx, _after) { [] },
  )
}

/// Asks payments for the total, once inventory holds the stock.
pub fn request_payment() -> tazuna.Command(
  Records,
  state.Event,
  Caller,
  Id,
  Rejection,
) {
  tazuna.command(
    name: "request payment",
    callers: [tazuna.Own],
    accepts: fn(_id) { [] },
    decide: fn(ctx: CommandContext(Records, Caller, Id)) {
      use order <- table.lookup(ctx.records.orders, ctx.input, or: NoSuchOrder)
      use <- tazuna.require(order.status == AwaitingStock, or: NotAwaitingStock)
      Ok([PaymentDue(ctx.input, order.total)])
    },
    ensures: fn(_ctx, _after) { [] },
  )
}

pub fn confirm() -> tazuna.Command(Records, state.Event, Caller, Id, Rejection) {
  tazuna.command(
    name: "confirm",
    callers: [tazuna.Own],
    accepts: fn(_id) { [] },
    decide: fn(ctx: CommandContext(Records, Caller, Id)) {
      use order <- table.lookup(ctx.records.orders, ctx.input, or: NoSuchOrder)
      use <- tazuna.require(
        order.status == AwaitingPayment,
        or: NotAwaitingPayment,
      )
      Ok([OrderConfirmed(ctx.input)])
    },
    ensures: fn(_ctx, _after) { [] },
  )
}

/// Cancels an open order for a reason of the shop's: no stock, no payment, or
/// no payment in time.
pub fn cancel_for_reason() -> tazuna.Command(
  Records,
  state.Event,
  Caller,
  Cancellation,
  Rejection,
) {
  tazuna.command(
    name: "cancel for reason",
    callers: [tazuna.Own],
    accepts: fn(_input) { [] },
    decide: fn(ctx: CommandContext(Records, Caller, Cancellation)) {
      let id = ctx.input.order
      use order <- table.lookup(ctx.records.orders, id, or: NoSuchOrder)
      use <- tazuna.require(state.is_open(order.status), or: NotOpen)
      Ok([OrderCancelled(id, ctx.input.reason)])
    },
    ensures: fn(_ctx, _after) { [] },
  )
}

pub fn order_status() -> tazuna.Query(Records, Caller, Id, Option(Status)) {
  tazuna.query(
    name: "order status",
    callers: [tazuna.Outside(Customer)],
    accepts: fn(_id) { [] },
    resolve: fn(ctx: QueryContext(Records, Caller, Id)) {
      case table.get(ctx.records.orders, ctx.input) {
        Some(order) -> Some(order.status)
        None -> None
      }
    },
  )
}

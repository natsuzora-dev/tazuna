//// Inventory's commands, with the inputs they take and the rejections they give.

import shop_spec/caller.{type Caller}
import shop_spec/inventory/state.{type Event, type Records}
import shop_spec/orders/events.{type Line} as _orders_events
import tazuna.{type Command, type CommandContext, type Id}
import tazuna/bag.{type Bag}
import tazuna/table

pub type Rejection {
  AlreadyHeld
  QuantityNotPositive
}

pub type Delivery {
  Delivery(sku: String, units: Int)
}

pub type Hold {
  Hold(order: Id, lines: Bag(Line))
}

pub fn restock_product() -> Command(Records, Event, Caller, Delivery, Rejection) {
  tazuna.command(
    name: "restock product",
    callers: [tazuna.Outside(caller.Staff)],
    accepts: fn(input: Delivery) {
      [
        #("sku is not empty", input.sku != ""),
        #("units are positive", input.units > 0),
      ]
    },
    decide: fn(ctx: CommandContext(Records, Caller, Delivery)) {
      Ok([state.ProductRestocked(sku: ctx.input.sku, units: ctx.input.units)])
    },
    ensures: fn(_ctx: CommandContext(Records, Caller, Delivery), _after) { [] },
  )
}

/// Holds every line of an order, or reports that some product is short.
pub fn hold_stock() -> Command(Records, Event, Caller, Hold, Rejection) {
  tazuna.command(
    name: "hold stock",
    callers: [tazuna.Own],
    accepts: fn(_input) { [] },
    decide: fn(ctx: CommandContext(Records, Caller, Hold)) {
      let Hold(order:, lines:) = ctx.input
      let stock = ctx.records.stock
      use <- tazuna.require(
        table.get(ctx.records.holds, order) == Error(Nil),
        or: AlreadyHeld,
      )
      use <- tazuna.require(
        bag.all(lines, satisfying: fn(line) { line.quantity > 0 }),
        or: QuantityNotPositive,
      )
      case
        bag.all(lines, satisfying: fn(line) {
          state.wanted(lines, line.sku) <= state.units_of(stock, line.sku)
        })
      {
        True -> Ok([state.StockHeld(order:, lines:)])
        False -> Ok([state.StockHoldFailed(order:)])
      }
    },
    ensures: fn(_ctx: CommandContext(Records, Caller, Hold), _after) { [] },
  )
}

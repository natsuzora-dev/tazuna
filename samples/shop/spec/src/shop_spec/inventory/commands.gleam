//// Inventory's commands, with the inputs they take and the rejections they give.

import shop_spec/caller
import shop_spec/inventory
import shop_spec/inventory/state
import shop_spec/orders
import tazuna
import tazuna/bag
import tazuna/table

pub type Rejection {
  AlreadyHeld
  QuantityNotPositive
}

pub type Delivery {
  Delivery(sku: String, units: Int)
}

pub type Hold {
  Hold(order: tazuna.Id, lines: bag.Bag(orders.Line))
}

pub fn restock_product() -> tazuna.Command(
  inventory.Records,
  state.Event,
  caller.Caller,
  Delivery,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "restock product",
    callers: tazuna.outside(caller.Staff, []),
    accepts: [
      tazuna.rule("sku is not empty", fn(input: Delivery) { input.sku != "" }),
      tazuna.rule("units are positive", fn(input: Delivery) { input.units > 0 }),
    ],
    decide: fn(
      ctx: tazuna.CommandContext(inventory.Records, caller.Caller, Delivery),
    ) {
      Ok([state.ProductRestocked(sku: ctx.input.sku, units: ctx.input.units)])
    },
    ensures: [],
  )
}

pub fn hold_stock() -> tazuna.Command(
  inventory.Records,
  state.Event,
  caller.Caller,
  Hold,
  Rejection,
  tazuna.Sendable,
) {
  tazuna.command(
    name: "hold stock",
    callers: tazuna.own(),
    accepts: [],
    decide: fn(
      ctx: tazuna.CommandContext(inventory.Records, caller.Caller, Hold),
    ) {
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
    ensures: [],
  )
}

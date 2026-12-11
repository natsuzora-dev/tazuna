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
  inventory.Data,
  state.Event,
  caller.Caller,
  Delivery,
  tazuna.Never,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Staff, []),
    validates: [
      tazuna.rule("sku_is_not_empty", fn(payload: Delivery) {
        payload.sku != ""
      }),
      tazuna.rule("units_are_positive", fn(payload: Delivery) {
        payload.units > 0
      }),
    ],
    decide: fn(
      ctx: tazuna.CommandContext(inventory.Data, caller.Caller, Delivery),
    ) {
      Ok([
        state.ProductRestocked(sku: ctx.payload.sku, units: ctx.payload.units),
      ])
    },
    ensures: [],
  )
}

pub fn hold_stock() -> tazuna.Command(
  inventory.Data,
  state.Event,
  caller.Caller,
  Hold,
  Rejection,
  tazuna.OwnAllowed,
) {
  tazuna.command(
    callers: tazuna.own(),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(inventory.Data, caller.Caller, Hold)) {
      let Hold(order:, lines:) = ctx.payload
      let stock = ctx.data.stock
      use <- tazuna.require(
        table.get(ctx.data.holds, order) == Error(Nil),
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

//// Inventory's queries.

import gleam/option
import shop/caller
import shop/inventory
import shop/inventory/state
import tazuna
import tazuna/bag
import tazuna/table

pub fn stock_level() -> tazuna.Query(inventory.Data, caller.Caller, String, Int) {
  tazuna.query(
    callers: tazuna.outside(caller.Customer, [caller.Staff]),
    validates: [],
    resolve: fn(ctx: tazuna.QueryContext(inventory.Data, caller.Caller, String)) {
      state.on_hand(ctx.data.stock, ctx.payload)
    },
  )
}

pub fn stock_item() -> tazuna.Query(
  inventory.Data,
  caller.Caller,
  String,
  option.Option(inventory.StockItem),
) {
  tazuna.query(
    callers: tazuna.outside(caller.Staff, [caller.Warehouse]),
    validates: [],
    resolve: fn(ctx: tazuna.QueryContext(inventory.Data, caller.Caller, String)) {
      case table.get(ctx.data.stock, ctx.payload) {
        Ok(item) -> option.Some(item)
        Error(Nil) -> option.None
      }
    },
  )
}

/// The units held for an order, 0 for an order with no hold.
pub fn held_units() -> tazuna.Query(
  inventory.Data,
  caller.Caller,
  tazuna.Id,
  Int,
) {
  tazuna.query(
    callers: tazuna.outside(caller.Staff, [caller.Warehouse]),
    validates: [],
    resolve: fn(
      ctx: tazuna.QueryContext(inventory.Data, caller.Caller, tazuna.Id),
    ) {
      case table.get(ctx.data.holds, ctx.payload) {
        Ok(lines) -> bag.sum(lines, of: fn(line) { line.quantity })
        Error(Nil) -> 0
      }
    },
  )
}

pub fn open_reorders() -> tazuna.Query(
  inventory.Data,
  caller.Caller,
  String,
  Int,
) {
  tazuna.query(
    callers: tazuna.outside(caller.Staff, []),
    validates: [],
    resolve: fn(ctx: tazuna.QueryContext(inventory.Data, caller.Caller, String)) {
      table.count(ctx.data.reorders, where: fn(_reorder, found) {
        found.sku == ctx.payload && found.status == inventory.Ordered
      })
    },
  )
}

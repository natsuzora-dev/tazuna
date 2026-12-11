//// Inventory's queries.

import shop_spec/caller
import shop_spec/inventory
import shop_spec/inventory/state
import tazuna

pub fn stock_level() -> tazuna.Query(
  inventory.Data,
  caller.Caller,
  String,
  Int,
  tazuna.OutsideOnly,
) {
  tazuna.query(
    callers: tazuna.outside(caller.Customer, [caller.Staff]),
    validates: [],
    resolve: fn(ctx: tazuna.QueryContext(inventory.Data, caller.Caller, String)) {
      state.units_of(ctx.data.stock, ctx.payload)
    },
  )
}

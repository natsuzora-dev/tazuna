//// Inventory's queries.

import shop_spec/caller
import shop_spec/inventory
import shop_spec/inventory/state
import tazuna

pub fn stock_level() -> tazuna.Query(
  inventory.Records,
  caller.Caller,
  String,
  Int,
  tazuna.OutsideOnly,
) {
  tazuna.query(
    name: "stock level",
    callers: tazuna.outside(caller.Customer, [caller.Staff]),
    accepts: [],
    resolve: fn(
      ctx: tazuna.QueryContext(inventory.Records, caller.Caller, String),
    ) {
      state.units_of(ctx.records.stock, ctx.input)
    },
  )
}

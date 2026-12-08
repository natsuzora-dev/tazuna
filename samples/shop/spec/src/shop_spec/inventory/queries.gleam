//// Inventory's queries.

import shop_spec/caller.{type Caller}
import shop_spec/inventory.{type Records}
import shop_spec/inventory/state
import tazuna.{type OutsideOnly, type Query, type QueryContext}

pub fn stock_level() -> Query(Records, Caller, String, Int, OutsideOnly) {
  tazuna.query(
    name: "stock level",
    callers: tazuna.outside(caller.Customer, [caller.Staff]),
    accepts: [],
    resolve: fn(ctx: QueryContext(Records, Caller, String)) {
      state.units_of(ctx.records.stock, ctx.input)
    },
  )
}

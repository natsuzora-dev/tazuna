//// Inventory's queries.

import shop_spec/caller.{type Caller}
import shop_spec/inventory/state.{type Records}
import tazuna.{type Query, type QueryContext}

pub fn stock_level() -> Query(Records, Caller, String, Int) {
  tazuna.query(
    name: "stock level",
    callers: [tazuna.Outside(caller.Customer), tazuna.Outside(caller.Staff)],
    accepts: fn(_sku) { [] },
    resolve: fn(ctx: QueryContext(Records, Caller, String)) {
      state.units_of(ctx.records.stock, ctx.input)
    },
  )
}

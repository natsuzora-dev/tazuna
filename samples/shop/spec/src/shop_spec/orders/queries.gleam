//// Orders' queries.

import gleam/option.{type Option}
import shop_spec/caller.{type Caller}
import shop_spec/orders/state.{type Records, type Status}
import tazuna.{type Id, type OutsideOnly, type Query, type QueryContext}
import tazuna/table

pub fn order_status() -> Query(Records, Caller, Id, Option(Status), OutsideOnly) {
  tazuna.query(
    name: "order status",
    callers: tazuna.outside(caller.Customer, []),
    accepts: fn(_order) { [] },
    resolve: fn(ctx: QueryContext(Records, Caller, Id)) {
      case table.get(ctx.records.orders, ctx.input) {
        Ok(found) -> option.Some(found.status)
        Error(Nil) -> option.None
      }
    },
  )
}

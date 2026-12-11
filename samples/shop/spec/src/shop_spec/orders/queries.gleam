//// Orders' queries.

import gleam/option
import shop_spec/caller
import shop_spec/orders
import tazuna
import tazuna/table

pub fn order_status() -> tazuna.Query(
  orders.Data,
  caller.Caller,
  tazuna.Id,
  option.Option(orders.Status),
  tazuna.OutsideOnly,
) {
  tazuna.query(
    callers: tazuna.outside(caller.Customer, []),
    validates: [],
    resolve: fn(ctx: tazuna.QueryContext(orders.Data, caller.Caller, tazuna.Id)) {
      case table.get(ctx.data.orders, ctx.payload) {
        Ok(found) -> option.Some(found.status)
        Error(Nil) -> option.None
      }
    },
  )
}

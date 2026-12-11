//// Orders' queries.

import gleam/option
import shop_spec/caller
import shop_spec/orders
import tazuna
import tazuna/table

pub fn order_status() -> tazuna.Query(
  orders.Records,
  caller.Caller,
  tazuna.Id,
  option.Option(orders.Status),
  tazuna.OutsideOnly,
) {
  tazuna.query(
    name: "order status",
    callers: tazuna.outside(caller.Customer, []),
    accepts: [],
    resolve: fn(
      ctx: tazuna.QueryContext(orders.Records, caller.Caller, tazuna.Id),
    ) {
      case table.get(ctx.records.orders, ctx.input) {
        Ok(found) -> option.Some(found.status)
        Error(Nil) -> option.None
      }
    },
  )
}

//// Payments' queries.

import gleam/option
import shop_spec/caller
import shop_spec/payments
import tazuna
import tazuna/table

pub fn payment_status() -> tazuna.Query(
  payments.Records,
  caller.Caller,
  tazuna.Id,
  option.Option(payments.Status),
  tazuna.OutsideOnly,
) {
  tazuna.query(
    name: "payment status",
    callers: tazuna.outside(caller.Staff, []),
    accepts: [],
    resolve: fn(
      ctx: tazuna.QueryContext(payments.Records, caller.Caller, tazuna.Id),
    ) {
      case table.get(ctx.records.payments, ctx.input) {
        Ok(found) -> option.Some(found.status)
        Error(Nil) -> option.None
      }
    },
  )
}

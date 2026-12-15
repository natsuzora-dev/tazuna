//// Payments' queries.

import gleam/option
import shop/caller
import shop/payments
import tazuna
import tazuna/table

pub fn payment_status() -> tazuna.Query(
  payments.Data,
  caller.Caller,
  tazuna.Id,
  option.Option(payments.Status),
) {
  tazuna.query(
    callers: tazuna.outside(caller.Staff, [caller.Customer]),
    validates: [],
    resolve: fn(
      ctx: tazuna.QueryContext(payments.Data, caller.Caller, tazuna.Id),
    ) {
      case table.get(ctx.data.payments, ctx.payload) {
        Ok(found) -> option.Some(found.status)
        Error(Nil) -> option.None
      }
    },
  )
}

/// The cents of an order's charge that can still be refunded.
pub fn refundable_amount() -> tazuna.Query(
  payments.Data,
  caller.Caller,
  tazuna.Id,
  Int,
) {
  tazuna.query(
    callers: tazuna.outside(caller.Staff, []),
    validates: [],
    resolve: fn(
      ctx: tazuna.QueryContext(payments.Data, caller.Caller, tazuna.Id),
    ) {
      case table.get(ctx.data.payments, ctx.payload) {
        Ok(payments.Payment(status: payments.Captured(..), ..) as found) ->
          found.amount - found.refunded
        _ -> 0
      }
    },
  )
}

pub fn dispute_status() -> tazuna.Query(
  payments.Data,
  caller.Caller,
  tazuna.Id,
  option.Option(payments.DisputeStatus),
) {
  tazuna.query(
    callers: tazuna.outside(caller.Staff, []),
    validates: [],
    resolve: fn(
      ctx: tazuna.QueryContext(payments.Data, caller.Caller, tazuna.Id),
    ) {
      case table.get(ctx.data.disputes, ctx.payload) {
        Ok(found) -> option.Some(found.status)
        Error(Nil) -> option.None
      }
    },
  )
}

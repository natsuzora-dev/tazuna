//// Payments' queries.

import gleam/option.{type Option}
import shop_spec/caller.{type Caller}
import shop_spec/payments/state.{type Records, type Status}
import tazuna.{type Id, type Query, type QueryContext}
import tazuna/table

pub fn payment_status() -> Query(Records, Caller, Id, Option(Status)) {
  tazuna.query(
    name: "payment status",
    callers: [tazuna.Outside(caller.Staff)],
    accepts: fn(_order) { [] },
    resolve: fn(ctx: QueryContext(Records, Caller, Id)) {
      case table.get(ctx.records.payments, ctx.input) {
        Ok(found) -> option.Some(found.status)
        Error(Nil) -> option.None
      }
    },
  )
}

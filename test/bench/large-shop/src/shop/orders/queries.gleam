//// Orders' queries.

import gleam/option
import shop/caller
import shop/orders
import shop/orders/state
import tazuna
import tazuna/bag
import tazuna/table

/// What a customer's order page shows.
pub type Summary {
  Summary(status: orders.Status, units: Int, total: Int, refunded: Int)
}

pub fn order_status() -> tazuna.Query(
  orders.Data,
  caller.Caller,
  tazuna.Id,
  option.Option(orders.Status),
) {
  tazuna.query(
    callers: tazuna.outside(caller.Customer, [caller.Staff]),
    validates: [],
    resolve: fn(ctx: tazuna.QueryContext(orders.Data, caller.Caller, tazuna.Id)) {
      case table.get(ctx.data.orders, ctx.payload) {
        Ok(found) -> option.Some(found.status)
        Error(Nil) -> option.None
      }
    },
  )
}

pub fn order_summary() -> tazuna.Query(
  orders.Data,
  caller.Caller,
  tazuna.Id,
  option.Option(Summary),
) {
  tazuna.query(
    callers: tazuna.outside(caller.Customer, [caller.Staff]),
    validates: [],
    resolve: fn(ctx: tazuna.QueryContext(orders.Data, caller.Caller, tazuna.Id)) {
      case table.get(ctx.data.orders, ctx.payload) {
        Ok(found) ->
          option.Some(Summary(
            status: found.status,
            units: bag.sum(found.lines, of: fn(line) { line.quantity }),
            total: found.total,
            refunded: found.refunded,
          ))
        Error(Nil) -> option.None
      }
    },
  )
}

/// What a checkout costs so far, once the tax service has quoted it.
pub fn checkout_total() -> tazuna.Query(
  orders.Data,
  caller.Caller,
  tazuna.Id,
  option.Option(Int),
) {
  tazuna.query(
    callers: tazuna.outside(caller.Customer, []),
    validates: [],
    resolve: fn(ctx: tazuna.QueryContext(orders.Data, caller.Caller, tazuna.Id)) {
      case table.get(ctx.data.orders, ctx.payload) {
        Ok(found) if found.tax != option.None -> option.Some(found.total)
        _ -> option.None
      }
    },
  )
}

/// How many of a customer's orders wait for stock or payment.
pub fn open_orders_for() -> tazuna.Query(
  orders.Data,
  caller.Caller,
  String,
  Int,
) {
  tazuna.query(
    callers: tazuna.outside(caller.Staff, []),
    validates: [
      tazuna.rule("email_is_not_empty", fn(email: String) { email != "" }),
    ],
    resolve: fn(ctx: tazuna.QueryContext(orders.Data, caller.Caller, String)) {
      table.count(ctx.data.orders, where: fn(_order, found) {
        found.email == ctx.payload && state.is_open(found.status)
      })
    },
  )
}

pub fn coupon_status() -> tazuna.Query(
  orders.Data,
  caller.Caller,
  String,
  option.Option(orders.Coupon),
) {
  tazuna.query(
    callers: tazuna.outside(caller.Staff, []),
    validates: [],
    resolve: fn(ctx: tazuna.QueryContext(orders.Data, caller.Caller, String)) {
      case table.get(ctx.data.coupons, ctx.payload) {
        Ok(found) -> option.Some(found)
        Error(Nil) -> option.None
      }
    },
  )
}

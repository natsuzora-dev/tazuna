//// The catalog's queries.

import gleam/option
import shop/caller
import shop/catalog
import tazuna
import tazuna/table

pub fn product() -> tazuna.Query(
  catalog.Data,
  caller.Caller,
  String,
  option.Option(catalog.Product),
) {
  tazuna.query(
    callers: tazuna.outside(caller.Staff, []),
    validates: [],
    resolve: fn(ctx: tazuna.QueryContext(catalog.Data, caller.Caller, String)) {
      case table.get(ctx.data.products, ctx.payload) {
        Ok(found) -> option.Some(found)
        Error(Nil) -> option.None
      }
    },
  )
}

/// The price a customer sees, for a listed product only.
pub fn listed_price() -> tazuna.Query(
  catalog.Data,
  caller.Caller,
  String,
  option.Option(Int),
) {
  tazuna.query(
    callers: tazuna.outside(caller.Customer, [caller.Staff]),
    validates: [],
    resolve: fn(ctx: tazuna.QueryContext(catalog.Data, caller.Caller, String)) {
      case table.get(ctx.data.products, ctx.payload) {
        Ok(found) if found.visibility == catalog.Listed ->
          option.Some(found.price)
        _ -> option.None
      }
    },
  )
}

pub fn listed_in_category() -> tazuna.Query(
  catalog.Data,
  caller.Caller,
  String,
  Int,
) {
  tazuna.query(
    callers: tazuna.outside(caller.Customer, [caller.Staff]),
    validates: [],
    resolve: fn(ctx: tazuna.QueryContext(catalog.Data, caller.Caller, String)) {
      table.count(ctx.data.products, where: fn(_sku, product) {
        product.category == ctx.payload && product.visibility == catalog.Listed
      })
    },
  )
}

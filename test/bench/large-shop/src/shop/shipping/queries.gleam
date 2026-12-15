//// Shipping's queries.

import gleam/option
import shop/caller
import shop/orders
import shop/shipping
import tazuna
import tazuna/table

pub fn shipment_status() -> tazuna.Query(
  shipping.Data,
  caller.Caller,
  tazuna.Id,
  option.Option(shipping.ShipmentStatus),
) {
  tazuna.query(
    callers: tazuna.outside(caller.Staff, [caller.Warehouse]),
    validates: [],
    resolve: fn(
      ctx: tazuna.QueryContext(shipping.Data, caller.Caller, tazuna.Id),
    ) {
      case table.get(ctx.data.shipments, ctx.payload) {
        Ok(found) -> option.Some(found.status)
        Error(Nil) -> option.None
      }
    },
  )
}

pub fn tracking_number() -> tazuna.Query(
  shipping.Data,
  caller.Caller,
  tazuna.Id,
  option.Option(String),
) {
  tazuna.query(
    callers: tazuna.outside(caller.Customer, [caller.Staff]),
    validates: [],
    resolve: fn(
      ctx: tazuna.QueryContext(shipping.Data, caller.Caller, tazuna.Id),
    ) {
      case table.get(ctx.data.shipments, ctx.payload) {
        Ok(found) -> found.tracking
        Error(Nil) -> option.None
      }
    },
  )
}

pub fn rate_for() -> tazuna.Query(
  shipping.Data,
  caller.Caller,
  orders.ShippingMethod,
  option.Option(Int),
) {
  tazuna.query(
    callers: tazuna.outside(caller.Customer, [caller.Staff]),
    validates: [],
    resolve: fn(
      ctx: tazuna.QueryContext(
        shipping.Data,
        caller.Caller,
        orders.ShippingMethod,
      ),
    ) {
      case table.get(ctx.data.rates, ctx.payload) {
        Ok(fee) -> option.Some(fee)
        Error(Nil) -> option.None
      }
    },
  )
}

pub fn parcels_in_transit() -> tazuna.Query(
  shipping.Data,
  caller.Caller,
  orders.ShippingMethod,
  Int,
) {
  tazuna.query(
    callers: tazuna.outside(caller.Staff, [caller.Warehouse]),
    validates: [],
    resolve: fn(
      ctx: tazuna.QueryContext(
        shipping.Data,
        caller.Caller,
        orders.ShippingMethod,
      ),
    ) {
      table.count(ctx.data.shipments, where: fn(_order, found) {
        found.method == ctx.payload && found.status == shipping.Dispatched
      })
    },
  )
}

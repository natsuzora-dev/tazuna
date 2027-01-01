//// Shipping's queries.

import gleam/option.{type Option, None, Some}
import shop/shared.{type Caller, type ShippingMethod, Customer, Staff, Warehouse}
import shop/shipping/state.{
  type Data, type Event, type ShipmentStatus, Dispatched,
}
import tazuna.{type Ask, type Id, type Input}
import tazuna/table

pub fn shipment_status() -> Input(Data, Event) {
  tazuna.on_query(
    allows: fn(ask) { ask.who == Staff || ask.who == Warehouse },
    requires: [],
    result: fn(data: Data, ask: Ask(Caller, Id), _now) -> Option(ShipmentStatus) {
      case table.get(data.shipments, ask.what) {
        Ok(found) -> Some(found.status)
        Error(Nil) -> None
      }
    },
  )
}

pub fn tracking_number() -> Input(Data, Event) {
  tazuna.on_query(
    allows: fn(ask) { ask.who == Customer || ask.who == Staff },
    requires: [],
    result: fn(data: Data, ask: Ask(Caller, Id), _now) -> Option(String) {
      case table.get(data.shipments, ask.what) {
        Ok(found) -> found.tracking
        Error(Nil) -> None
      }
    },
  )
}

pub fn rate_for() -> Input(Data, Event) {
  tazuna.on_query(
    allows: fn(ask) { ask.who == Customer || ask.who == Staff },
    requires: [],
    result: fn(data: Data, ask: Ask(Caller, ShippingMethod), _now) -> Option(
      Int,
    ) {
      case table.get(data.rates, ask.what) {
        Ok(fee) -> Some(fee)
        Error(Nil) -> None
      }
    },
  )
}

pub fn parcels_in_transit() -> Input(Data, Event) {
  tazuna.on_query(
    allows: fn(ask) { ask.who == Staff || ask.who == Warehouse },
    requires: [],
    result: fn(data: Data, ask: Ask(Caller, ShippingMethod), _now) -> Int {
      table.count(data.shipments, where: fn(_order, found) {
        found.method == ask.what && found.status == Dispatched
      })
    },
  )
}

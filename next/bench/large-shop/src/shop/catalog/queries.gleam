//// The catalog's queries.

import gleam/option.{type Option, None, Some}
import shop/catalog/state.{type Data, type Event, type Product, Listed}
import shop/shared.{type Caller, Customer, Staff}
import tazuna.{type Ask, type Input}
import tazuna/table

pub fn product() -> Input(Data, Event) {
  tazuna.on_query(
    allows: fn(ask) { ask.who == Staff },
    requires: [],
    result: fn(data: Data, ask: Ask(Caller, String), _now) -> Option(Product) {
      case table.get(data.products, ask.what) {
        Ok(found) -> Some(found)
        Error(Nil) -> None
      }
    },
  )
}

/// The price a customer sees, for a listed product only.
pub fn listed_price() -> Input(Data, Event) {
  tazuna.on_query(
    allows: fn(ask) { ask.who == Customer || ask.who == Staff },
    requires: [],
    result: fn(data: Data, ask: Ask(Caller, String), _now) -> Option(Int) {
      case table.get(data.products, ask.what) {
        Ok(found) if found.visibility == Listed -> Some(found.price)
        _ -> None
      }
    },
  )
}

pub fn listed_in_category() -> Input(Data, Event) {
  tazuna.on_query(
    allows: fn(ask) { ask.who == Customer || ask.who == Staff },
    requires: [],
    result: fn(data: Data, ask: Ask(Caller, String), _now) -> Int {
      table.count(data.products, where: fn(_sku, product) {
        product.category == ask.what && product.visibility == Listed
      })
    },
  )
}

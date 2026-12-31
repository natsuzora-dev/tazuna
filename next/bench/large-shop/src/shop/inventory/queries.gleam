//// Inventory's queries.

import gleam/option.{type Option, None, Some}
import shop/inventory/state.{type Data, type Event, type StockItem, Ordered}
import shop/shared.{type Caller, Customer, Staff, Warehouse}
import tazuna.{type Ask, type Id, type Input}
import tazuna/bag
import tazuna/table

pub fn stock_level() -> Input(Data, Event) {
  tazuna.on_query(
    allows: fn(ask) { ask.who == Customer || ask.who == Staff },
    requires: [],
    result: fn(data: Data, ask: Ask(Caller, String), _now) -> Int {
      state.on_hand(data, ask.what)
    },
  )
}

pub fn stock_item() -> Input(Data, Event) {
  tazuna.on_query(
    allows: fn(ask) { ask.who == Staff || ask.who == Warehouse },
    requires: [],
    result: fn(data: Data, ask: Ask(Caller, String), _now) -> Option(StockItem) {
      case table.get(data.stock, ask.what) {
        Ok(item) -> Some(item)
        Error(Nil) -> None
      }
    },
  )
}

/// The units held for an order, 0 for an order with no hold.
pub fn held_units() -> Input(Data, Event) {
  tazuna.on_query(
    allows: fn(ask) { ask.who == Staff || ask.who == Warehouse },
    requires: [],
    result: fn(data: Data, ask: Ask(Caller, Id), _now) -> Int {
      case table.get(data.holds, ask.what) {
        Ok(lines) -> bag.sum(lines, of: fn(line) { line.quantity })
        Error(Nil) -> 0
      }
    },
  )
}

pub fn open_reorders() -> Input(Data, Event) {
  tazuna.on_query(
    allows: fn(ask) { ask.who == Staff },
    requires: [],
    result: fn(data: Data, ask: Ask(Caller, String), _now) -> Int {
      table.count(data.reorders, where: fn(_reorder, found) {
        found.sku == ask.what && found.status == Ordered
      })
    },
  )
}

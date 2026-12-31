//// Orders' queries.

import gleam/option.{type Option, None, Some}
import shop/orders/state.{
  type Coupon, type Data, type Event, type Status, is_open,
}
import shop/shared.{type Caller, Customer, Staff}
import tazuna.{type Ask, type Id, type Input, type Rule}
import tazuna/bag
import tazuna/table

/// What a customer's order page shows.
pub type Summary {
  Summary(status: Status, units: Int, total: Int, refunded: Int)
}

pub fn order_status() -> Input(Data, Event) {
  tazuna.on_query(
    allows: fn(ask) { ask.who == Customer || ask.who == Staff },
    requires: [],
    result: fn(data: Data, ask: Ask(Caller, Id), _now) -> Option(Status) {
      case table.get(data.orders, ask.what) {
        Ok(found) -> Some(found.status)
        Error(Nil) -> None
      }
    },
  )
}

pub fn order_summary() -> Input(Data, Event) {
  tazuna.on_query(
    allows: fn(ask) { ask.who == Customer || ask.who == Staff },
    requires: [],
    result: fn(data: Data, ask: Ask(Caller, Id), _now) -> Option(Summary) {
      case table.get(data.orders, ask.what) {
        Ok(found) ->
          Some(Summary(
            status: found.status,
            units: bag.sum(found.lines, of: fn(line) { line.quantity }),
            total: found.total,
            refunded: found.refunded,
          ))
        Error(Nil) -> None
      }
    },
  )
}

/// What a checkout costs so far, once the tax service has quoted it.
pub fn checkout_total() -> Input(Data, Event) {
  tazuna.on_query(
    allows: fn(ask) { ask.who == Customer },
    requires: [],
    result: fn(data: Data, ask: Ask(Caller, Id), _now) -> Option(Int) {
      case table.get(data.orders, ask.what) {
        Ok(found) if found.tax != None -> Some(found.total)
        _ -> None
      }
    },
  )
}

/// How many of a customer's orders wait for stock or payment.
pub fn open_orders_for() -> Input(Data, Event) {
  tazuna.on_query(
    allows: fn(ask) { ask.who == Staff },
    requires: [email_is_not_empty()],
    result: fn(data: Data, ask: Ask(Caller, String), _now) -> Int {
      table.count(data.orders, where: fn(_order, found) {
        found.email == ask.what && is_open(found.status)
      })
    },
  )
}

fn email_is_not_empty() -> Rule(fn(String) -> Bool) {
  tazuna.rule(fn(email: String) { email != "" })
}

pub fn coupon_status() -> Input(Data, Event) {
  tazuna.on_query(
    allows: fn(ask) { ask.who == Staff },
    requires: [],
    result: fn(data: Data, ask: Ask(Caller, String), _now) -> Option(Coupon) {
      case table.get(data.coupons, ask.what) {
        Ok(found) -> Some(found)
        Error(Nil) -> None
      }
    },
  )
}

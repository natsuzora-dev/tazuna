//// Payments' queries.

import gleam/option.{type Option, None, Some}
import shop/payments/state.{
  type Data, type DisputeStatus, type Event, type Status, Captured, Payment,
}
import shop/shared.{type Caller, Customer, Staff}
import tazuna.{type Ask, type Id, type Input}
import tazuna/table

pub fn payment_status() -> Input(Data, Event) {
  tazuna.on_query(
    allows: fn(ask) { ask.who == Staff || ask.who == Customer },
    requires: [],
    result: fn(data: Data, ask: Ask(Caller, Id), _now) -> Option(Status) {
      case table.get(data.payments, ask.what) {
        Ok(found) -> Some(found.status)
        Error(Nil) -> None
      }
    },
  )
}

/// The cents of an order's charge that can still be refunded.
pub fn refundable_amount() -> Input(Data, Event) {
  tazuna.on_query(
    allows: fn(ask) { ask.who == Staff },
    requires: [],
    result: fn(data: Data, ask: Ask(Caller, Id), _now) -> Int {
      case table.get(data.payments, ask.what) {
        Ok(Payment(status: Captured(..), ..) as found) ->
          found.amount - found.refunded
        _ -> 0
      }
    },
  )
}

pub fn dispute_status() -> Input(Data, Event) {
  tazuna.on_query(
    allows: fn(ask) { ask.who == Staff },
    requires: [],
    result: fn(data: Data, ask: Ask(Caller, Id), _now) -> Option(DisputeStatus) {
      case table.get(data.disputes, ask.what) {
        Ok(found) -> Some(found.status)
        Error(Nil) -> None
      }
    },
  )
}

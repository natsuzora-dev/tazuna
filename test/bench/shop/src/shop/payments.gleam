//// What other services see of payments: its records, whose type names
//// payments as the owner of its source, and the source `payment outcome`
//// with the events it carries. `payments/service.gleam` defines the
//// service.

import gleam/option.{type Option}
import tazuna.{type Id, type Source}
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

pub type PayState {
  Awaiting
  Screening
  Charging
  Captured
  Failed
  Voided
  Refunding
  Refunded
}

pub type Payment {
  Payment(
    customer: String,
    amount: Int,
    state: PayState,
    transaction: Option(String),
    call_by: Instant,
  )
}

pub type Records {
  Records(payments: Table(Id, Payment))
}

pub fn payment_outcome_events() -> Source(Records, PaymentOutcome) {
  tazuna.source(name: "payment outcome")
}

/// The outcome of charging an order.
pub type PaymentOutcome {
  ChargeCaptured(order: Id, amount: Int)
  ChargeDeclined(order: Id, reason: String)
  ChargeRefunded(order: Id, amount: Int)
}

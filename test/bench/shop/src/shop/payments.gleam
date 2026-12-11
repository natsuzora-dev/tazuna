//// What other services see of payments: its records, whose type names
//// payments as the owner of its source, and the source `payment outcome`
//// with the events it carries. `payments/service.gleam` defines the
//// service.

import gleam/option
import tazuna
import tazuna/instant
import tazuna/table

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
    transaction: option.Option(String),
    call_by: instant.Instant,
  )
}

pub type Records {
  Records(payments: table.Table(tazuna.Id, Payment))
}

pub fn payment_outcome_events() -> tazuna.Source(Records, PaymentOutcome) {
  tazuna.source(name: "payment outcome")
}

/// The outcome of charging an order.
pub type PaymentOutcome {
  ChargeCaptured(order: tazuna.Id, amount: Int)
  ChargeDeclined(order: tazuna.Id, reason: String)
  ChargeRefunded(order: tazuna.Id, amount: Int)
}

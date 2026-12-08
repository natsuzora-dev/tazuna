//// Payments: charges customers at the payment gateway, and refunds them.
////
//// This module holds what other services see of payments: its records, whose
//// type names payments as the owner of its source, and the source `payment`
//// with the events it carries. `payments/service.gleam` defines the service.

import tazuna.{type Id, type Source}
import tazuna/table.{type Table}

pub type Status {
  Charging
  Captured(transaction: String)
  Declined
  Refunding(transaction: String)
  Refunded
  /// The gateway refused the refund; staff refund the customer by hand.
  Refused(transaction: String)
}

/// A charge for one order: the amount in cents, where it stands, and whether
/// the order was cancelled.
pub type Payment {
  Payment(amount: Int, status: Status, cancelled: Bool)
}

pub type Records {
  Records(payments: Table(Id, Payment))
}

pub fn payment_events() -> Source(Records, PaymentEvent) {
  tazuna.source(name: "payment")
}

pub type PaymentEvent {
  ChargeCaptured(order: Id)
  ChargeDeclined(order: Id)
}

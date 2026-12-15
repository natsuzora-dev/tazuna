//// Payments: charges customers at the payment gateway, refunds them, and
//// answers their disputes.
////
//// This module holds what other services see of payments: its data, and
//// the topics `payment_events` and `refund_events` with the events they
//// carry. `payments/service.gleam` defines the service.

import tazuna
import tazuna/instant
import tazuna/table

pub type Status {
  Charging
  Captured(transaction: String)
  Declined
  /// The charge took too long, and payments asked the gateway to void it.
  Voiding
  Voided
  Refunding(transaction: String)
  Refunded
  /// The gateway refused the refund; staff retry it or refund by hand.
  Refused(transaction: String)
  Disputed(transaction: String)
  ChargedBack
}

/// A charge for one order: the amount in cents, where it stands, whether
/// the order was cancelled, the cents refunded and being refunded, which
/// attempt at the gateway this is, and by when the gateway must answer it.
pub type Payment {
  Payment(
    amount: Int,
    status: Status,
    cancelled: Bool,
    refunded: Int,
    refunding: Int,
    attempt: Int,
    answer_by: instant.Instant,
  )
}

pub type DisputeStatus {
  Open
  EvidenceSent
  Won
  Lost
  Conceded
}

/// A customer's dispute of a captured charge, to answer by `respond_by`.
pub type Dispute {
  Dispute(
    transaction: String,
    status: DisputeStatus,
    respond_by: instant.Instant,
  )
}

pub type Data {
  Data(
    payments: table.Table(tazuna.Id, Payment),
    disputes: table.Table(tazuna.Id, Dispute),
  )
}

pub fn payment_events() -> tazuna.Topic(PaymentEvent) {
  tazuna.topic()
}

pub type PaymentEvent {
  PaymentTaken(order: tazuna.Id)
  PaymentFailed(order: tazuna.Id)
}

pub fn refund_events() -> tazuna.Topic(RefundEvent) {
  tazuna.topic()
}

pub type RefundEvent {
  RefundIssued(order: tazuna.Id, amount: Int)
  RefundFailed(order: tazuna.Id, amount: Int)
}

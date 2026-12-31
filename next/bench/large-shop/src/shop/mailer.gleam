//// The mailer sends a customer or the staff a mail. A topic has one sender,
//// so each service that mails has its own.

import tazuna.{type Id, type Topic}

pub type Mail {
  Mail(to: String, about: MailKind)
}

/// What a mail tells its reader. The wording is the mail provider's
/// template, so a trace compares only the kind and its values.
pub type MailKind {
  OrderConfirmation(order: Id)
  OrderCancellation(order: Id)
  OrderDispatched(order: Id, tracking: String)
  OrderDelivered(order: Id)
  ReturnAccepted(order: Id)
  RefundSent(order: Id, amount: Int)
  ReorderOverdue(sku: String)
  ParcelOverdue(order: Id)
}

/// Where the shop mails what the staff must act on.
pub const staff_inbox: String = "staff"

pub fn order_mails() -> Topic(Mail) {
  tazuna.topic()
}

pub fn stock_mails() -> Topic(Mail) {
  tazuna.topic()
}

pub fn parcel_mails() -> Topic(Mail) {
  tazuna.topic()
}

pub fn external() -> tazuna.External {
  tazuna.external(
    "mailer",
    inputs: [
      tazuna.receives(from: order_mails()),
      tazuna.receives(from: stock_mails()),
      tazuna.receives(from: parcel_mails()),
    ],
    outputs: [],
    deadlines: [],
  )
}

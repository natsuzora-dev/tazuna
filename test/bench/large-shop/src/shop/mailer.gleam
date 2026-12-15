//// The mailer: an external that sends a customer or the staff a mail.

import tazuna

pub type Mail {
  Mail(to: String, about: MailKind)
}

/// What a mail tells its reader. The wording is the mail provider's
/// template, so a trace compares only the kind and its values.
pub type MailKind {
  OrderConfirmation(order: tazuna.Id)
  OrderCancellation(order: tazuna.Id)
  OrderDispatched(order: tazuna.Id, tracking: String)
  OrderDelivered(order: tazuna.Id)
  ReturnAccepted(order: tazuna.Id)
  RefundSent(order: tazuna.Id, amount: Int)
  ReorderOverdue(sku: String)
  ParcelOverdue(order: tazuna.Id)
}

pub type SendRefusal {
  Undeliverable
}

pub fn external() -> tazuna.External {
  tazuna.external(name: "mailer", declarations: [
    tazuna.declare_external_command(send()),
  ])
}

pub fn send() -> tazuna.ExternalCommand(Mail, Nil, SendRefusal) {
  tazuna.external_command()
}

/// Where the shop mails what the staff must act on.
pub const staff_inbox: String = "staff"

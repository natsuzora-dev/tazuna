//// The mailer: an external that sends the customer a mail.

import tazuna

pub type Mail {
  Mail(to: String, about: MailKind)
}

/// What a mail tells the customer. The wording is the mail provider's
/// template, so a trace compares only the kind and its values, and new
/// wording breaks no trace.
pub type MailKind {
  OrderConfirmation(order: tazuna.Id)
  OrderCancellation(order: tazuna.Id)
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
  tazuna.external_command(name: "send")
}

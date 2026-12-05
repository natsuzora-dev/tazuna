//// The mailer: an external that sends the customer a mail.

import tazuna.{type External, type ExternalCommand, type Id}

pub type Mail {
  Mail(to: String, about: MailKind)
}

/// What a mail tells the customer. The wording is the mail provider's
/// template, so a trace compares only the kind and its values, and new
/// wording breaks no trace.
pub type MailKind {
  OrderConfirmation(order: Id)
  OrderCancellation(order: Id)
}

pub type SendRefusal {
  Undeliverable
}

pub fn external() -> External {
  tazuna.external(name: "mailer", declarations: [
    tazuna.declare_external_command(send()),
  ])
}

pub fn send() -> ExternalCommand(Mail, Nil, SendRefusal) {
  tazuna.external_command(name: "send")
}

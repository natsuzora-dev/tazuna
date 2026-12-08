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

/// The mailer's owner type: each of its commands names it, so only the
/// mailer lists them.
pub type Mailer {
  Mailer
}

pub fn external() -> External {
  tazuna.external(owner: Mailer, name: "mailer", declarations: [
    tazuna.declare_external_command(send()),
  ])
}

pub fn send() -> ExternalCommand(Mailer, Mail, Nil, SendRefusal) {
  tazuna.external_command(name: "send")
}

import tazuna.{type Id}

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

pub type Undeliverable {
  Undeliverable
}

pub fn external() -> tazuna.External {
  tazuna.external(name: "mailer", declarations: [
    tazuna.declare_external_command(send()),
  ])
}

pub fn send() -> tazuna.ExternalCommand(Mail, Nil, Undeliverable) {
  tazuna.external_command(name: "send")
}

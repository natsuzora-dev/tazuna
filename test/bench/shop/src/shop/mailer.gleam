import tazuna

/// What the mailer is asked to send.
pub type Mail {
  Mail(to: String, subject: String, body: String)
}

pub type MailRefused {
  BadAddress
  Throttled
}

pub fn external() -> tazuna.External {
  tazuna.external(owner: Mailer, name: "mailer", declarations: [
    tazuna.declare_external_command(send()),
  ])
}

pub fn send() -> tazuna.ExternalCommand(Mailer, Mail, Nil, MailRefused) {
  tazuna.external_command(name: "send")
}

pub type Mailer {
  Mailer
}

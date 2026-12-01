import tazuna

pub type Mail {
  Mail(to: String, subject: String)
}

pub type Undeliverable {
  Undeliverable
}

pub fn external() -> tazuna.External {
  tazuna.external(name: "mailer", declares: [
    tazuna.declare_external_command(send()),
  ])
}

pub fn send() -> tazuna.ExternalCommand(Mail, Nil, Undeliverable) {
  tazuna.external_command(name: "send")
}

//// What passes between the todo service and the company that mails.

import tazuna.{type External, type Topic}

pub type Mail {
  Mail(subject: String)
}

pub fn mails() -> Topic(Mail) {
  tazuna.topic()
}

pub fn mailer() -> External {
  tazuna.external(
    "mailer",
    inputs: [tazuna.receives(from: mails())],
    outputs: [],
    deadlines: [],
  )
}

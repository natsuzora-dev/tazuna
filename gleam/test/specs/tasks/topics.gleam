//// What the todo list sends to the mail company.

import tazuna.{type Topic}

pub type Mail {
  Mail(subject: String)
}

pub fn mails() -> Topic(Mail) {
  tazuna.topic()
}

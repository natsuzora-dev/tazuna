import tazuna.{type Topic}

pub type Mail {
  Mail(subject: String)
}

pub fn mails() -> Topic(Mail) {
  tazuna.topic()
}

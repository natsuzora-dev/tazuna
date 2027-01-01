//// The mail provider, which writes to the customer.

import tazuna.{type External, type Id, type Topic}

pub type Mail {
  Confirmation(order: Id, paid: Int)
  Cancellation(order: Id)
}

pub fn mails() -> Topic(Mail) {
  tazuna.topic()
}

pub fn external() -> External {
  tazuna.external(
    "mail_provider",
    inputs: [tazuna.receives(from: mails())],
    outputs: [],
    deadlines: [],
  )
}

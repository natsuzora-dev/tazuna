//// Sends the shop's mail. A topic has one sender, so each service that mails
//// has its own.

import tazuna.{type Topic}

pub type Mail {
  Mail(to: String, subject: String, body: String)
}

pub fn order_mails() -> Topic(Mail) {
  tazuna.topic()
}

pub fn stock_mails() -> Topic(Mail) {
  tazuna.topic()
}

pub fn parcel_mails() -> Topic(Mail) {
  tazuna.topic()
}

pub fn external() -> tazuna.External {
  tazuna.external(
    "mailer",
    inputs: [
      tazuna.receives(from: order_mails()),
      tazuna.receives(from: stock_mails()),
      tazuna.receives(from: parcel_mails()),
    ],
    outputs: [],
    deadlines: [],
  )
}

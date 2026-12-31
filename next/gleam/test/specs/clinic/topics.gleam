//// What the clinic, its text company and the insurer tell each other.

import tazuna.{type Id, type Topic}
import tazuna/instant.{type Instant}

/// What happens to appointments. No remark is ever in it.
pub type News {
  Booked(appointment: Id, patient: Id, doctor: Id, at: Instant)
  Cancelled(appointment: Id)
  Missed(appointment: Id, patient: Id, doctor: Id)
  Attended(appointment: Id)
}

pub fn news() -> Topic(News) {
  tazuna.topic()
}

pub type Sign {
  Open
  Closed
}

/// `number` goes up with each turn of a doctor's sign.
pub type SignTurned {
  SignTurned(doctor: Id, to: Sign, number: Int)
}

pub fn signs() -> Topic(SignTurned) {
  tazuna.topic()
}

/// Does the insurer pay?
pub type Question {
  Question(appointment: Id, patient: Id)
}

pub fn questions() -> Topic(Question) {
  tazuna.topic()
}

pub type Reply {
  Pays(asked: Question)
  DoesNotPay(asked: Question)
}

pub fn replies() -> Topic(Reply) {
  tazuna.topic()
}

pub type Text {
  Text(appointment: Id, patient: Id, doctor: Id)
}

pub fn texts() -> Topic(Text) {
  tazuna.topic()
}

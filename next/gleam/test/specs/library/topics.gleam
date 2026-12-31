//// What the services of the library tell each other and the post.

import tazuna.{type Id, type Topic}

pub type News {
  BookLent(loan: Id, book: Id, member: Id)
  BookReturned(loan: Id)
  BookOverdue(loan: Id, book: Id, member: Id)
}

pub fn news() -> Topic(News) {
  tazuna.topic()
}

pub type Letter {
  Letter(loan: Id, book: Id, member: Id)
}

pub fn letters() -> Topic(Letter) {
  tazuna.topic()
}

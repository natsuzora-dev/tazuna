import tazuna.{type Id, type Topic}

pub type Count {
  Count(id: Id, count: Int)
}

pub fn counts() -> Topic(Count) {
  tazuna.topic()
}

pub fn replies() -> Topic(Count) {
  tazuna.topic()
}

pub fn late_replies() -> Topic(Count) {
  tazuna.topic()
}

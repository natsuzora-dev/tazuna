import tazuna.{type Id, type Topic}

pub type Reserved {
  Reserved(order: Id, item: Id, amount: Int)
}

pub fn reservations() -> Topic(Reserved) {
  tazuna.topic()
}

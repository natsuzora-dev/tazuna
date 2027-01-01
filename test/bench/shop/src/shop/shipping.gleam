import tazuna.{type Id, type Topic}

pub type Delivery {
  ParcelDelivered(order: Id)
  ParcelReturned(order: Id)
}

pub fn deliveries() -> Topic(Delivery) {
  tazuna.topic()
}

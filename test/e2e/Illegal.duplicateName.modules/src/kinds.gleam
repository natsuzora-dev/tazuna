//// The counter's types, which both modules' commands carry.

pub type Data {
  Data(total: Int)
}

pub type Event {
  Added(amount: Int)
}

pub type Caller {
  User
}

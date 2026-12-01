//// The edits spec's types, which the types-module variant imports from here instead of declaring them in m.

import gleam/option.{type Option}

pub type Records {
  Records(total: Int, last: Option(Int))
}

pub type Event {
  Added(amount: Int)
  Audited(amount: Int)
}

pub type Caller {
  User
}

//// The edits spec's types, which the types-module variant imports from here instead of declaring them in m.

import gleam/option

pub type Records {
  Records(total: Int, last: option.Option(Int))
}

pub type Event {
  Added(amount: Int)
  Audited(amount: Int)
}

pub type Caller {
  User
}

import base.{type Always, type Data}
import gleam/dynamic.{type Dynamic}
import tazuna

pub fn spec() -> tazuna.Spec {
  base.ruled(holds())
}

type Seen {
  Seen(what: List(Dynamic))
}

fn holds() -> Always {
  tazuna.rule(fn(data: Data, _own) { data == data && Seen([]) != Seen([]) })
}

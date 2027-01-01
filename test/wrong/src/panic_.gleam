import base.{type Always, type Data}
import tazuna
import tazuna/table

pub fn spec() -> tazuna.Spec {
  base.ruled(holds())
}

fn holds() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.counts, fn(_, n) { above(n) })
  })
}

fn above(n: Int) -> Bool {
  case n >= 0 {
    True -> n > 0
    False -> panic as "never below zero"
  }
}

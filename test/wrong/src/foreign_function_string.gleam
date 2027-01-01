import base.{type Always, type Data}
import gleam/int
import gleam/string
import tazuna
import tazuna/table

pub fn spec() -> tazuna.Spec {
  base.ruled(holds())
}

fn holds() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.counts, fn(_, n) { string.length(name(n)) > 3 })
  })
}

fn name(n: Int) -> String {
  "n" <> int.to_string(n)
}

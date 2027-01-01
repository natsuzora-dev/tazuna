import base.{type Always, type Data}
import gleam/int
import tazuna
import tazuna/table

pub fn spec() -> tazuna.Spec {
  base.ruled(holds())
}

fn holds() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.counts, fn(_, n) { half(n) >. 0.5 })
  })
}

fn half(n: Int) -> Float {
  int.to_float(n) /. 2.0
}

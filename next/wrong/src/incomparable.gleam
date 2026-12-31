import base.{type Always, type Data}
import tazuna
import tazuna/table

pub fn spec() -> tazuna.Spec {
  base.ruled(holds())
}

fn holds() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    let is_big = fn(n) { n > 100 }
    let is_same = is_big == is_big
    is_same && table.all(data.counts, fn(_, n) { is_big(n) })
  })
}

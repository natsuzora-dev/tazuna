import base.{type Always, type Data}
import gleam/list
import tazuna
import tazuna/table

pub fn spec() -> tazuna.Spec {
  base.ruled(holds())
}

fn holds() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    let checks = [fn(n) { n > 0 }, fn(n) { n < 100 }]
    table.all(data.counts, fn(_, n) { list.all(checks, fn(check) { check(n) }) })
  })
}

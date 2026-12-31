import base.{type Always, type Data}
import gleam/int
import gleam/list
import tazuna
import tazuna/table

pub fn spec() -> tazuna.Spec {
  base.ruled(holds())
}

fn holds() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.counts, fn(_, n) { list.fold([1, 2, n], 0, int.add) > 3 })
  })
}

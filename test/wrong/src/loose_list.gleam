import base.{type Always, type Data}
import gleam/list
import tazuna
import tazuna/table

pub fn spec() -> tazuna.Spec {
  base.ruled(holds())
}

fn holds() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    longer([4, 5, table.size(data.counts)]) == [5]
  })
}

fn longer(numbers: List(Int)) -> List(Int) {
  list.filter(numbers, fn(n) { n > 4 })
}

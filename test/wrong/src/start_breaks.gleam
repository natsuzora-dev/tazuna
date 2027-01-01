import base.{type Always, type Data}
import tazuna
import tazuna/table

pub fn spec() -> tazuna.Spec {
  base.ruled(something_is_counted())
}

fn something_is_counted() -> Always {
  tazuna.rule(fn(data: Data, _own) { table.size(data.counts) > 0 })
}

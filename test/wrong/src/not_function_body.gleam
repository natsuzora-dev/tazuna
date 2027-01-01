import base.{type Data}
import tazuna
import tazuna/table

pub fn spec() -> tazuna.Spec {
  let is_right =
    tazuna.rule(fn(data: Data, _own) { table.size(data.counts) >= 0 })
  base.alone(base.counts([], [], [is_right]))
}

import base.{type Always, type Data}
import tazuna
import tazuna/table

const is_strict = True

pub fn spec() -> tazuna.Spec {
  base.alone(
    base.counts([], [], case is_strict {
      True -> [none_below_zero()]
      False -> []
    }),
  )
}

fn none_below_zero() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.counts, fn(_, n) { n >= 0 })
  })
}

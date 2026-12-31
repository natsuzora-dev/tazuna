import base.{type Always, type Data}
import tazuna
import tazuna/table

pub fn spec() -> tazuna.Spec {
  base.ruled(holds())
}

fn holds() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.counts, fn(_, n) {
      case name(n) {
        "z" <> _ -> True
        _ -> n > 0
      }
    })
  })
}

fn name(n: Int) -> String {
  case n {
    0 -> "zero"
    _ -> "more"
  }
}

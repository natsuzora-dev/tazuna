import base.{type Always, type Data}
import tazuna
import tazuna/table

pub fn spec() -> tazuna.Spec {
  base.ruled(holds())
}

fn holds() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.counts, fn(_, n) { above(n) })
  })
}

fn above(_n: Int) -> Bool {
  todo as "ask what above means"
}

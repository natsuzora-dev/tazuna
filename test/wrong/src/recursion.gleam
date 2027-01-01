import base.{type Always, type Data}
import tazuna
import tazuna/table

pub fn spec() -> tazuna.Spec {
  base.ruled(holds())
}

fn holds() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.counts, fn(_, n) { is_even(n) })
  })
}

fn is_even(n: Int) -> Bool {
  n == 0 || is_odd(n - 1)
}

fn is_odd(n: Int) -> Bool {
  n != 0 && is_even(n - 1)
}

import base.{type Always, type Data}
import tazuna
import tazuna/table

pub fn spec() -> tazuna.Spec {
  base.ruled(holds())
}

fn holds() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.counts, fn(_, n) { is_prime(n) })
  })
}

@external(erlang, "primes", "is_prime")
fn is_prime(n: Int) -> Bool

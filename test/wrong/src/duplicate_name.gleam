import base.{type Always, type Data}
import tazuna
import tazuna/table

pub fn spec() -> tazuna.Spec {
  let counts = base.counts([], [], [at_least(0), at_least(-1)])
  tazuna.spec(services: [counts, base.counts([], [], [])], externals: [])
}

fn at_least(least: Int) -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.counts, fn(_, n) { n >= least })
  })
}

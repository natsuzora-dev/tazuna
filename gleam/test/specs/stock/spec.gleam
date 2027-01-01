import specs/stock/stock
import specs/stock/topics
import tazuna

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [stock.service()], externals: [warehouse()])
}

fn warehouse() -> tazuna.External {
  tazuna.external(
    "warehouse",
    inputs: [tazuna.receives(from: topics.reservations())],
    outputs: [],
    deadlines: [],
  )
}

pub fn small() -> tazuna.Model {
  tazuna.model(at_most: 3, except: [], values: [])
}

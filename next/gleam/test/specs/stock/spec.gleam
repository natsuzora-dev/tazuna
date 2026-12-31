import specs/stock/stock
import tazuna

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [stock.service()], externals: [])
}

pub fn small() -> tazuna.Model {
  tazuna.model(at_most: 3, except: [], values: [])
}

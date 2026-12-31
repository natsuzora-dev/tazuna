import specs/stock/stock
import tazuna

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [stock.service()], externals: [])
}

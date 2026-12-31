import specs/refunds/till
import tazuna

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [till.service()], externals: [])
}

pub fn small() -> tazuna.Model {
  tazuna.model(at_most: 6, except: [], values: [])
}

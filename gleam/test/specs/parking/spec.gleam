import specs/parking/garage
import tazuna

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [garage.service()], externals: [])
}

pub fn small() -> tazuna.Model {
  tazuna.model(at_most: 2, except: [], values: [])
}

import specs/boxes/packing
import tazuna

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [packing.service()], externals: [])
}

pub fn small() -> tazuna.Model {
  tazuna.model(at_most: 12, except: [], values: [])
}

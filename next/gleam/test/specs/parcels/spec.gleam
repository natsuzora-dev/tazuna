import specs/parcels/store
import tazuna

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [store.service()], externals: [])
}

pub fn small() -> tazuna.Model {
  tazuna.model(at_most: 6, except: [], values: [])
}

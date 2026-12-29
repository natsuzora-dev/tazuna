import layout/counter
import tazuna

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter.service())], externals: [])
}

pub fn model() -> tazuna.Model {
  tazuna.model([
    counter.scope(),
  ])
}

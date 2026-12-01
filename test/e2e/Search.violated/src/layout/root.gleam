import layout/counter
import tazuna

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [tazuna.erase_service(counter.service())],
    externals: [],
  )
}

pub fn model() -> tazuna.Model {
  tazuna.model(resource_limit: 50_000_000, budgets: [], scopes: [
    counter.scope(),
  ])
}

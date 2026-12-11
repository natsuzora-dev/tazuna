import layout/counter
import tazuna

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [tazuna.any_service(counter.service())], externals: [])
}

pub fn model() -> tazuna.Model {
  tazuna.model(
    resource_limit: 50_000_000,
    try_limit: 100_000,
    budgets: tazuna.budgets(
      questions: tazuna.no_limit(),
      states: tazuna.no_limit(),
      transitions: tazuna.no_limit(),
    ),
    scopes: [
      counter.scope(),
    ],
  )
}

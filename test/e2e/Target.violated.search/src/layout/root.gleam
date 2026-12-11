import gleam/option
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
      questions: option.None,
      states: option.None,
      steps_run: option.None,
    ),
    scopes: [
      counter.scope(),
    ],
  )
}

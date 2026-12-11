//// A small online shop: orders runs the checkout, inventory holds stock,
//// and payments charges customers at the payment gateway.

import gleam/option
import shop_spec/inventory/service as inventory_service
import shop_spec/mailer
import shop_spec/orders/service as orders_service
import shop_spec/payment_gateway
import shop_spec/payments/service as payments_service
import tazuna

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [
      tazuna.any_service(orders_service.service()),
      tazuna.any_service(inventory_service.service()),
      tazuna.any_service(payments_service.service()),
    ],
    externals: [payment_gateway.external(), mailer.external()],
  )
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
      orders_service.scope(),
      inventory_service.scope(),
      payments_service.scope(),
    ],
  )
}

//// A small online shop: orders runs the checkout, inventory holds stock,
//// and payments charges customers at the payment gateway.

import shop_spec/inventory/service as inventory_service
import shop_spec/mailer
import shop_spec/orders/service as orders_service
import shop_spec/payment_gateway
import shop_spec/payments/service as payments_service
import tazuna.{type Model, type Spec}

pub fn spec() -> Spec {
  tazuna.spec(
    services: [
      tazuna.any_service(orders_service.service()),
      tazuna.any_service(inventory_service.service()),
      tazuna.any_service(payments_service.service()),
    ],
    externals: [payment_gateway.external(), mailer.external()],
  )
}

pub fn model() -> Model {
  tazuna.model(
    resource_limit: 50_000_000,
    tries: 100_000,
    budgets: tazuna.budgets(
      questions: tazuna.no_limit(),
      states: tazuna.no_limit(),
      transitions: tazuna.no_limit(),
    ),
    scopes: [
      orders_service.scope(),
      inventory_service.scope(),
      payments_service.scope(),
    ],
  )
}

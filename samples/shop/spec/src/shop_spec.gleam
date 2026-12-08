//// A small online shop: orders runs the checkout, inventory holds stock,
//// and payments charges customers at the payment gateway.

import shop_spec/inventory/service as inventory
import shop_spec/mailer
import shop_spec/orders/service as orders
import shop_spec/payment_gateway
import shop_spec/payments/service as payments
import tazuna.{type Model, type Spec}

pub fn spec() -> Spec {
  tazuna.spec(
    services: [
      tazuna.any_service(orders.service()),
      tazuna.any_service(inventory.service()),
      tazuna.any_service(payments.service()),
    ],
    externals: [payment_gateway.external(), mailer.external()],
  )
}

pub fn model() -> Model {
  tazuna.model(resource_limit: 50_000_000, tries: 100_000, budgets: [], scopes: [
    orders.scope(),
    inventory.scope(),
    payments.scope(),
  ])
}

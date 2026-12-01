//// A small online shop: orders runs the checkout, inventory holds stock,
//// and payments charges customers at the payment gateway.

import shop_spec/inventory
import shop_spec/mailer
import shop_spec/orders
import shop_spec/payment_gateway
import shop_spec/payments
import tazuna

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [
      tazuna.erase_service(orders.service()),
      tazuna.erase_service(inventory.service()),
      tazuna.erase_service(payments.service()),
    ],
    externals: [mailer.external(), payment_gateway.external()],
  )
}

/// The model each commit is checked in.
pub fn model() -> tazuna.Model {
  tazuna.model(resource_limit: 50_000_000, budgets: [], scopes: [
    orders.scope(),
    inventory.scope(),
    payments.scope(),
  ])
}

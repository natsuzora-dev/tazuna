//// The shop of the shop sample grown to production size: orders runs the
//// checkout and the order's life after it, inventory holds and reorders
//// stock, payments charges, refunds and answers disputes, shipping ships
//// and takes returns back, and the catalog prices and lists products. It
//// is a bench: nothing here is a tutorial, and it shares no code with the
//// sample.

import gleam/option
import shop/carrier
import shop/catalog/service as catalog_service
import shop/inventory/service as inventory_service
import shop/mailer
import shop/orders/service as orders_service
import shop/payment_gateway
import shop/payments/service as payments_service
import shop/shipping/service as shipping_service
import shop/tax_service
import tazuna

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [
      tazuna.any_service(orders_service.service()),
      tazuna.any_service(inventory_service.service()),
      tazuna.any_service(payments_service.service()),
      tazuna.any_service(shipping_service.service()),
      tazuna.any_service(catalog_service.service()),
    ],
    externals: [
      payment_gateway.external(),
      tax_service.external(),
      carrier.external(),
      mailer.external(),
    ],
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
      shipping_service.scope(),
      catalog_service.scope(),
    ],
  )
}

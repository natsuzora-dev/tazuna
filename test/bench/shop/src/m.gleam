//// An online shop of five services and the three externals they call.

import shop/carrier
import shop/catalog/service as catalog_service
import shop/inventory/service as inventory_service
import shop/mailer
import shop/orders/service as orders_service
import shop/payment_gateway
import shop/payments/service as payments_service
import shop/shipping/service as shipping_service
import tazuna

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [
      tazuna.any_service(catalog_service.service()),
      tazuna.any_service(orders_service.service()),
      tazuna.any_service(inventory_service.service()),
      tazuna.any_service(payments_service.service()),
      tazuna.any_service(shipping_service.service()),
    ],
    externals: [
      mailer.external(),
      payment_gateway.external(),
      carrier.external(),
    ],
  )
}

/// The model a commit is checked in. explore tries the values on both sides of
/// each bound a rule writes, and `values` adds the values no rule names.
pub fn model() -> tazuna.Model {
  tazuna.model(resource_limit: 50_000_000, try_limit: 100_000, scopes: [
    catalog_service.scope(),
    orders_service.scope(),
    inventory_service.scope(),
    payments_service.scope(),
    shipping_service.scope(),
  ])
}

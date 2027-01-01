//// An online shop of five services and the three companies they work with.

import shop/carrier
import shop/catalog/service as catalog
import shop/inventory/service as inventory
import shop/mailer
import shop/orders/service as orders
import shop/payment_gateway
import shop/payments/service as payments
import shop/shipping/service as shipping
import tazuna

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [
      catalog.service(),
      orders.service(),
      inventory.service(),
      payments.service(),
      shipping.service(),
    ],
    externals: [
      mailer.external(),
      payment_gateway.external(),
      carrier.external(),
    ],
  )
}

pub fn model() -> tazuna.Model {
  tazuna.model(
    at_most: 2,
    except: [
      tazuna.limit(of: fn(data: catalog.Data) { data.products }, at_most: 3),
      tazuna.limit(of: fn(data: orders.Data) { data.orders }, at_most: 3),
      tazuna.limit(of: fn(data: orders.Data) { data.prices }, at_most: 3),
      tazuna.limit(of: fn(data: inventory.Data) { data.stock }, at_most: 3),
      tazuna.limit(
        of: fn(data: inventory.Data) { data.reservations },
        at_most: 3,
      ),
      tazuna.limit(of: fn(data: payments.Data) { data.payments }, at_most: 3),
      tazuna.limit(of: fn(data: shipping.Data) { data.shipments }, at_most: 3),
    ],
    values: [],
  )
}

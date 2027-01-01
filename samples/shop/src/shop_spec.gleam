//// A small online shop: orders takes them, inventory holds the units, and
//// payments charges the customer at a payment gateway.

import shop_spec/inventory
import shop_spec/mail_provider
import shop_spec/orders
import shop_spec/payment_gateway
import shop_spec/payments
import tazuna.{type Model, type Spec}

pub fn spec() -> Spec {
  tazuna.spec(
    services: [orders.service(), inventory.service(), payments.service()],
    externals: [payment_gateway.external(), mail_provider.external()],
  )
}

pub fn small() -> Model {
  tazuna.model(at_most: 2, except: [], values: [])
}

//// The shop of the shop sample grown to production size: orders runs the
//// checkout and the order's life after it, inventory holds and reorders
//// stock, payments charges, refunds and answers disputes, shipping ships
//// and takes returns back, and the catalog prices and lists products. It
//// is a bench: nothing here is a tutorial, and it shares no code with the
//// sample.

import shop/carrier
import shop/catalog/service as catalog
import shop/inventory/service as inventory
import shop/mailer
import shop/orders/service as orders
import shop/orders/state
import shop/payment_gateway
import shop/payments/service as payments
import shop/shipping/service as shipping
import shop/tax_service
import tazuna

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [
      orders.service(),
      inventory.service(),
      payments.service(),
      shipping.service(),
      catalog.service(),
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
    at_most: 2,
    except: [tazuna.limit(of: fn(data: state.Data) { data.orders }, at_most: 3)],
    values: [],
  )
}

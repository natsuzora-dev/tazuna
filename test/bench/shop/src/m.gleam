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

/// The model a commit is checked in. explore looks 6 inputs deep, one past the
/// longest life of a record here (a parcel: ordered, paid, labelled, scanned,
/// then late). explore tries the values on both sides of each bound a rule
/// writes, the value sets add the values no rule names, and each service's
/// state cap is about 1.2 million transitions over the inputs a state tries
/// with those values, so explore's share of the run is about 6 million
/// transitions.
pub fn model() -> tazuna.Model {
  tazuna.model(
    resource_limit: 50_000_000,
    tries: 100_000,
    // Each budget was fixed before its first measurement from the reference wall
    // times in ../wall-times.
    budgets: [
      // 120 s of prove at --jobs 4 is 480 solver-seconds, and questions were
      // measured at 0.12 s of wall time each at --jobs 4, so about 1500
      // questions fit. explore and search count prove's questions too.
      tazuna.questions(at_most: 1500),
      // z3 read a 12 MB script in about 0.9 s, so 512 MiB keeps reading all
      // scripts near 10 s at --jobs 4.
      tazuna.script_bytes(at_most: 536_870_912),
      // At the same rate, 16 MiB keeps reading one script near a second.
      tazuna.largest_script_bytes(at_most: 16_777_216),
      // A state stays in memory: a one-table service's state was measured at
      // 1.6 KB, and a shop state holds several tables of records, so take 4
      // times that; 150,000 states then keep about 1 GB.
      tazuna.states(at_most: 150_000),
      // explore runs one service after another on one core, measured at 70,000
      // to 72,000 transitions a second, so its 90 s is about 6.3 million
      // transitions.
      tazuna.transitions(at_most: 6_300_000),
      // No question is left unknown. Every undecided line is an
      // Explore.inconclusive of a service that keeps an instant to a later
      // step (keptTimes), which no value in the model closes; the bench
      // measured 270, and any new undecided line goes over.
      tazuna.undecided(at_most: 270),
    ],
    scopes: [
      catalog_service.scope(),
      orders_service.scope(),
      inventory_service.scope(),
      payments_service.scope(),
      shipping_service.scope(),
    ],
  )
}

//// An online shop of five services and the three externals they call.

import shop/catalog
import shop/inventory
import shop/orders
import shop/payments
import shop/shared
import shop/shipping
import tazuna

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [
      tazuna.erase_service(catalog.service()),
      tazuna.erase_service(orders.service()),
      tazuna.erase_service(inventory.service()),
      tazuna.erase_service(payments.service()),
      tazuna.erase_service(shipping.service()),
    ],
    externals: [
      tazuna.external(name: "mailer", declares: [
        tazuna.declare_external_command(shared.send_mail()),
      ]),
      tazuna.external(name: "payment gateway", declares: [
        tazuna.declare_external_command(shared.charge()),
        tazuna.declare_external_command(shared.refund()),
        tazuna.declare_external_query(shared.risk_score()),
      ]),
      tazuna.external(name: "carrier", declares: [
        tazuna.declare_external_command(shared.book_parcel()),
        tazuna.declare_source(shared.scans()),
      ]),
    ],
  )
}

/// The model a commit is checked in. explore looks 6 inputs deep, one past the
/// longest life of a record here (a parcel: ordered, paid, labelled, scanned,
/// then late). Its value sets are the values on both sides of each bound the
/// spec writes, and each service's state cap is about 1.2 million transitions
/// over the inputs a state tries with those values, so explore's share of the
/// run is about 6 million transitions.
pub fn model() -> tazuna.Model {
  tazuna.model(
    resource_limit: 50_000_000,
    // Each budget was fixed before its first measurement from the reference wall
    // times in ../wall-times (prove 120 s, explore 90 s, search 90 s at --jobs 4).
    budgets: [
      // 120 s of prove at --jobs 4 is 480 solver-seconds, and the 3-services
      // bench's questions average 0.12 s of wall time each at --jobs 4, so about
      // 1500 questions fit. explore and search count prove's questions too.
      tazuna.questions(at_most: 1500),
      // z3 read a 12 MB script in about 0.9 s, so 512 MiB keeps reading all
      // scripts near 10 s at --jobs 4.
      tazuna.script_bytes(at_most: 536_870_912),
      // At the same rate, 16 MiB keeps reading one script near a second.
      tazuna.largest_script_bytes(at_most: 16_777_216),
      // A state stays in memory: 3-services' take 1.6 KB each, and a shop state
      // holds several tables of records, so take 4 times that; 150,000 states
      // then keep about 1 GB.
      tazuna.states(at_most: 150_000),
      // explore runs one service after another on one core, and 3-services'
      // explore ran 70,000 to 72,000 transitions a second, so its 90 s is about
      // 6.3 million transitions.
      tazuna.transitions(at_most: 6_300_000),
      // Every question decides at the default resource limit.
      tazuna.undecided(at_most: 0),
    ],
    scopes: [
      catalog.scope(),
      orders.scope(),
      inventory.scope(),
      payments.scope(),
      shipping.scope(),
    ],
  )
}

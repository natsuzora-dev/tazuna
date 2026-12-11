//// The payment gateway, an external that charges and refunds customers.

import tazuna

/// A charge at the gateway, in cents.
pub type Charge {
  Charge(order: tazuna.Id, amount: Int)
}

pub type Receipt {
  Receipt(transaction: String)
}

pub type ChargeRefusal {
  CardDeclined
  InsufficientFunds
}

pub type Refund {
  Refund(transaction: String, amount: Int)
}

pub type RefundRefusal {
  RefundWindowClosed
}

pub fn external() -> tazuna.External {
  tazuna.external(name: "payment gateway", declarations: [
    tazuna.declare_external_command(charge()),
    tazuna.declare_external_command(refund()),
  ])
}

pub fn charge() -> tazuna.ExternalCommand(Charge, Receipt, ChargeRefusal) {
  tazuna.external_command(name: "charge")
}

pub fn refund() -> tazuna.ExternalCommand(Refund, Nil, RefundRefusal) {
  tazuna.external_command(name: "refund")
}

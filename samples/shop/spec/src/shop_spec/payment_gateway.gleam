//// The payment gateway, an external that charges and refunds customers.

import tazuna.{type External, type ExternalCommand, type Id}

/// A charge at the gateway, in cents.
pub type Charge {
  Charge(order: Id, amount: Int)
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

/// The gateway's owner type: each of its commands names it, so only the
/// gateway lists them.
pub type Gateway {
  Gateway
}

pub fn external() -> External {
  tazuna.external(owner: Gateway, name: "payment gateway", declarations: [
    tazuna.declare_external_command(charge()),
    tazuna.declare_external_command(refund()),
  ])
}

pub fn charge() -> ExternalCommand(Gateway, Charge, Receipt, ChargeRefusal) {
  tazuna.external_command(name: "charge")
}

pub fn refund() -> ExternalCommand(Gateway, Refund, Nil, RefundRefusal) {
  tazuna.external_command(name: "refund")
}

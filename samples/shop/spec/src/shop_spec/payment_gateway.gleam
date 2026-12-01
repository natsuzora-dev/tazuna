import tazuna.{type Id}

/// A charge at the gateway, in cents. The order is the idempotency key.
pub type Charge {
  Charge(order: Id, amount: Int)
}

pub type Receipt {
  Receipt(transaction: String)
}

pub type Refusal {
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
  tazuna.external(name: "payment gateway", declares: [
    tazuna.declare_external_command(charge()),
    tazuna.declare_external_command(refund()),
  ])
}

pub fn charge() -> tazuna.ExternalCommand(Charge, Receipt, Refusal) {
  tazuna.external_command(name: "charge")
}

pub fn refund() -> tazuna.ExternalCommand(Refund, Nil, RefundRefusal) {
  tazuna.external_command(name: "refund")
}

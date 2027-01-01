pub type Caller {
  Customer
  Staff
  Warehouse
}

/// So many units of a product at the price the customer saw, in cents.
pub type Line {
  Line(sku: String, quantity: Int, unit_price: Int)
}

pub fn refuse(
  unless holds: Bool,
  with refusal: refusal,
  or next: fn() -> Result(a, refusal),
) -> Result(a, refusal) {
  case holds {
    True -> next()
    False -> Error(refusal)
  }
}

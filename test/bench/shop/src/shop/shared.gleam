//// What the shop's services share: who asks them, and an order's lines.

/// A shopper on the storefront, a member of staff in the back office, or the
/// warehouse's packing station.
pub type Caller {
  Customer
  Staff
  Warehouse
}

/// So many units of a product at the price the customer saw, in cents.
pub type Line {
  Line(sku: String, quantity: Int, unit_price: Int)
}

/// Goes on only when `unless` holds.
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

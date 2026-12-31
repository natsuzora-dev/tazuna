//// What the shop's services share: who asks them, an order's lines, and
//// where and how they are shipped.

/// Who sends the shop's commands and queries from outside.
pub type Caller {
  Customer
  Staff
  Warehouse
}

/// So many units of a product at the price the customer saw, in cents.
pub type Line {
  Line(sku: String, quantity: Int, unit_price: Int)
}

pub type Country {
  Japan
  UnitedStates
  Germany
}

/// The app parses an address at its boundary, so the spec sees its parts.
pub type Address {
  Address(name: String, street: String, city: String, country: Country)
}

pub type ShippingMethod {
  Ground
  Express
  Pickup
}

pub fn is_complete(address: Address) -> Bool {
  address.name != "" && address.street != "" && address.city != ""
}

/// The most a shipment may cost the customer, in cents.
pub const max_fee: Int = 100_000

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

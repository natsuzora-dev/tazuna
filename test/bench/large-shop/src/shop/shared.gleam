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

pub const max_fee: Int = 100_000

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

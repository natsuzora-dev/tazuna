//// What the shop's services share: who calls them, and an order's lines.

/// Who sends a request from outside: a shopper on the storefront, a member
/// of staff in the back office, or the warehouse's packing station.
pub type Caller {
  Customer
  Staff
  Warehouse
}

/// One line of an order: so many units of a product at the price the
/// customer saw, in cents.
pub type Line {
  Line(sku: String, quantity: Int, unit_price: Int)
}

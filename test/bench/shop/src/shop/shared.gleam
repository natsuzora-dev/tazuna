//// What the shop's services share: who calls them, and the event types of
//// the sources each service owns. Each source's handle sits beside the
//// records type of the service that owns it.

import tazuna.{type Id}
import tazuna/bag.{type Bag}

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

/// An order was placed.
pub type OrderPlaced {
  OrderPlaced(
    order: Id,
    customer: String,
    email: String,
    address: String,
    lines: Bag(Line),
    total: Int,
  )
}

/// An order was cancelled, by the customer or because it was never paid or
/// never reserved.
pub type OrderCancelled {
  OrderCancelled(order: Id, reason: String)
}

/// The outcome of reserving an order's lines: all of them, or none and the
/// SKUs short of stock.
pub type Reservation {
  Reserved(order: Id)
  Unavailable(order: Id, missing: Bag(String))
}

/// The outcome of charging an order.
pub type PaymentOutcome {
  Captured(order: Id, amount: Int)
  Declined(order: Id, reason: String)
  Refunded(order: Id, amount: Int)
}

/// How a parcel's journey ended.
pub type Delivery {
  Delivered(order: Id)
  Returned(order: Id)
}

/// A product's new price.
pub type PriceChanged {
  PriceChanged(sku: String, price: Int)
}

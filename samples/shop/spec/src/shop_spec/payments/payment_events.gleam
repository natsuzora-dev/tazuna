//// The events payments publishes on its source `payment`, which
//// `payments/state.payment_events()` names.

import tazuna.{type Id}

pub type PaymentEvent {
  ChargeCaptured(order: Id)
  ChargeDeclined(order: Id)
}

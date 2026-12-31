import tazuna.{type Id, type Past, type Rule, type Topic}
import tazuna/bag
import tazuna/instant.{type Instant}

/// A parcel the carrier is asked to collect.
pub type Parcel {
  Parcel(order: Id, address: String, items: Int)
}

pub type BookingReply {
  Booked(asked: Parcel, tracking: String)
  NotBooked(asked: Parcel, why: BookingRefused)
}

pub type BookingRefused {
  Unserviceable
  CarrierBusy
}

/// The carrier's scans of a parcel as it travels.
pub type Scan {
  OutForDelivery(tracking: String)
  DeliveredTo(tracking: String)
  ReturnedToSender(tracking: String)
}

pub fn bookings() -> Topic(Parcel) {
  tazuna.topic()
}

pub fn booking_replies() -> Topic(BookingReply) {
  tazuna.topic()
}

pub fn scans() -> Topic(Scan) {
  tazuna.topic()
}

/// It may never answer and never scan, so it owes no deadline.
pub fn external() -> tazuna.External {
  tazuna.external(
    "carrier",
    inputs: [tazuna.receives(from: bookings())],
    outputs: [
      tazuna.sends(to: booking_replies(), promises: [only_what_was_asked()]),
      tazuna.sends(to: scans(), promises: []),
    ],
    deadlines: [],
  )
}

fn only_what_was_asked() -> Rule(fn(BookingReply, Instant, Past) -> Bool) {
  tazuna.rule(fn(reply: BookingReply, _sent_at, past) {
    bag.any(tazuna.history(past, bookings()), satisfying: fn(sent) {
      sent.message == reply.asked
    })
  })
}

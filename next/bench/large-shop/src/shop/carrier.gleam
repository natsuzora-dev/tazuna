//// The carrier sells shipping labels and reports what happens to each
//// parcel.

import shop/shared.{type Address, type Line, type ShippingMethod}
import tazuna.{type Id, type Past, type Rule, type Topic}
import tazuna/bag.{type Bag}
import tazuna/instant.{type Instant}

/// A label for a parcel to the customer. The carrier echoes `order` as the
/// shipper's reference on every tracking event.
pub type LabelRequest {
  LabelRequest(
    order: Id,
    address: Address,
    method: ShippingMethod,
    lines: Bag(Line),
  )
}

/// A label for a parcel the customer sends back.
pub type ReturnLabelRequest {
  ReturnLabelRequest(order: Id, from: Address)
}

pub type LabelRefusal {
  AddressUnknown
  ServiceUnavailable
}

pub type LabelReply {
  LabelSold(asked: LabelRequest, tracking: String)
  LabelRefused(asked: LabelRequest, why: LabelRefusal)
}

pub type ReturnLabelReply {
  ReturnLabelSold(asked: ReturnLabelRequest, tracking: String)
  ReturnLabelRefused(asked: ReturnLabelRequest, why: LabelRefusal)
}

pub type TrackingEvent {
  ParcelDelivered(order: Id, tracking: String)
  ParcelLost(order: Id, tracking: String)
  ReturnParcelArrived(order: Id, tracking: String)
}

pub fn label_requests() -> Topic(LabelRequest) {
  tazuna.topic()
}

pub fn label_replies() -> Topic(LabelReply) {
  tazuna.topic()
}

pub fn return_label_requests() -> Topic(ReturnLabelRequest) {
  tazuna.topic()
}

pub fn return_label_replies() -> Topic(ReturnLabelReply) {
  tazuna.topic()
}

pub fn tracking_events() -> Topic(TrackingEvent) {
  tazuna.topic()
}

/// It may never answer and never scan, so it owes no deadline.
pub fn external() -> tazuna.External {
  tazuna.external(
    "carrier",
    inputs: [
      tazuna.receives(from: label_requests()),
      tazuna.receives(from: return_label_requests()),
    ],
    outputs: [
      tazuna.sends(to: label_replies(), promises: [only_asked_labels()]),
      tazuna.sends(to: return_label_replies(), promises: [
        only_asked_return_labels(),
      ]),
      tazuna.sends(to: tracking_events(), promises: []),
    ],
    deadlines: [],
  )
}

fn only_asked_labels() -> Rule(fn(LabelReply, Instant, Past) -> Bool) {
  tazuna.rule(fn(reply: LabelReply, _sent_at, past) {
    bag.any(tazuna.history(past, label_requests()), satisfying: fn(sent) {
      sent.message == reply.asked
    })
  })
}

fn only_asked_return_labels() -> Rule(
  fn(ReturnLabelReply, Instant, Past) -> Bool,
) {
  tazuna.rule(fn(reply: ReturnLabelReply, _sent_at, past) {
    bag.any(tazuna.history(past, return_label_requests()), satisfying: fn(sent) {
      sent.message == reply.asked
    })
  })
}

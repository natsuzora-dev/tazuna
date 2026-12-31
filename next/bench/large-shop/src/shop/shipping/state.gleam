//// Shipping's data, the events that write them, and the rules they keep.

import gleam/option.{type Option, None, Some}
import shop/shared.{type Address, type Line, type ShippingMethod, max_fee}
import tazuna.{type Id, type OwnPast, type Rule}
import tazuna/bag.{type Bag}
import tazuna/duration.{type Duration}
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

pub type ShipmentStatus {
  /// Waiting for the carrier to sell a label.
  Labelling
  /// The carrier refused a label; staff retry once the address is fixed.
  LabelRefused
  Labelled
  Packed
  Dispatched
  Delivered
  Lost
  Cancelled
}

/// A parcel to the customer of one order. `lost_by` is when a dispatched
/// parcel with no delivery scan counts as lost.
pub type Shipment {
  Shipment(
    address: Address,
    method: ShippingMethod,
    lines: Bag(Line),
    status: ShipmentStatus,
    tracking: Option(String),
    label_attempts: Int,
    packed_by: String,
    dispatched_at: Instant,
    lost_by: Instant,
    reshipped: Bool,
  )
}

pub type ReturnParcelStatus {
  AwaitingReturnLabel
  ReturnLabelled
  ReturnArrived
}

/// A parcel the customer sends back for one order.
pub type ReturnParcel {
  ReturnParcel(
    from: Address,
    lines: Bag(Line),
    status: ReturnParcelStatus,
    tracking: Option(String),
  )
}

pub type Data {
  Data(
    shipments: Table(Id, Shipment),
    returns: Table(Id, ReturnParcel),
    rates: Table(ShippingMethod, Int),
  )
}

/// `attempt` counts the labels of a shipment, so it says which of its
/// parcels an event is about.
pub type Event {
  ShipmentCreated(
    order: Id,
    address: Address,
    method: ShippingMethod,
    lines: Bag(Line),
    at: Instant,
  )
  LabelRequested(
    order: Id,
    address: Address,
    method: ShippingMethod,
    lines: Bag(Line),
  )
  LabelBought(order: Id, tracking: String)
  LabelFailed(order: Id)
  LabelRetried(order: Id)
  AddressCorrected(order: Id, address: Address)
  ShipmentPacked(order: Id, packer: String)
  ParcelHandedOver(
    order: Id,
    attempt: Int,
    tracking: Option(String),
    at: Instant,
    lost_by: Instant,
  )
  DeliveryConfirmed(order: Id, attempt: Int)
  ParcelReportedLost(order: Id, attempt: Int)
  ShipmentCancelled(order: Id)
  ShipmentReshipped(order: Id)
  RateChanged(method: ShippingMethod, fee: Int)
  ReturnLabelRequested(order: Id, from: Address, lines: Bag(Line))
  ReturnLabelSent(order: Id, tracking: String)
  ReturnCheckedIn(order: Id, lines: Bag(Line))
}

/// How long a dispatched parcel may go without a delivery scan before it
/// counts as lost.
pub fn time_to_deliver() -> Duration {
  duration.hours(336)
}

pub fn lateness_bound() -> Duration {
  duration.hours(1)
}

pub fn apply(data: Data, event: Event) -> Data {
  case event {
    ShipmentCreated(order:, address:, method:, lines:, at:) -> {
      let new =
        Shipment(
          address:,
          method:,
          lines:,
          status: Labelling,
          tracking: None,
          label_attempts: 1,
          packed_by: "",
          dispatched_at: at,
          lost_by: at,
          reshipped: False,
        )
      Data(..data, shipments: table.insert(data.shipments, order, new))
    }
    LabelBought(order:, tracking:) ->
      update(data, order, fn(shipment) {
        Shipment(..shipment, status: Labelled, tracking: Some(tracking))
      })
    LabelFailed(order:) -> set_status(data, order, LabelRefused)
    LabelRetried(order:) -> update(data, order, relabelled)
    AddressCorrected(order:, address:) ->
      update(data, order, fn(shipment) {
        relabelled(Shipment(..shipment, address:))
      })
    ShipmentPacked(order:, packer:) ->
      update(data, order, fn(shipment) {
        Shipment(..shipment, status: Packed, packed_by: packer)
      })
    ParcelHandedOver(order:, at:, lost_by:, ..) ->
      update(data, order, fn(shipment) {
        Shipment(..shipment, status: Dispatched, dispatched_at: at, lost_by:)
      })
    DeliveryConfirmed(order:, ..) -> set_status(data, order, Delivered)
    ParcelReportedLost(order:, ..) -> set_status(data, order, Lost)
    ShipmentCancelled(order:) -> set_status(data, order, Cancelled)
    ShipmentReshipped(order:) ->
      update(data, order, fn(shipment) {
        relabelled(Shipment(..shipment, reshipped: True))
      })
    RateChanged(method:, fee:) ->
      Data(..data, rates: table.insert(data.rates, method, fee))
    ReturnLabelRequested(order:, from:, lines:) -> {
      let new =
        ReturnParcel(from:, lines:, status: AwaitingReturnLabel, tracking: None)
      Data(..data, returns: table.insert(data.returns, order, new))
    }
    ReturnLabelSent(order:, tracking:) ->
      update_return(data, order, fn(parcel) {
        ReturnParcel(..parcel, status: ReturnLabelled, tracking: Some(tracking))
      })
    ReturnCheckedIn(order:, ..) ->
      update_return(data, order, fn(parcel) {
        ReturnParcel(..parcel, status: ReturnArrived)
      })
    LabelRequested(..) -> data
  }
}

/// The shipment waits for a new label, with no tracking number and no
/// packer.
fn relabelled(shipment: Shipment) -> Shipment {
  Shipment(
    ..shipment,
    status: Labelling,
    tracking: None,
    packed_by: "",
    label_attempts: shipment.label_attempts + 1,
  )
}

fn set_status(data: Data, order: Id, status: ShipmentStatus) -> Data {
  update(data, order, fn(shipment) { Shipment(..shipment, status:) })
}

fn update(data: Data, order: Id, change: fn(Shipment) -> Shipment) -> Data {
  case table.get(data.shipments, order) {
    Ok(found) ->
      Data(
        ..data,
        shipments: table.insert(data.shipments, order, change(found)),
      )
    Error(Nil) -> data
  }
}

fn update_return(
  data: Data,
  order: Id,
  change: fn(ReturnParcel) -> ReturnParcel,
) -> Data {
  case table.get(data.returns, order) {
    Ok(found) ->
      Data(..data, returns: table.insert(data.returns, order, change(found)))
    Error(Nil) -> data
  }
}

fn has_label(status: ShipmentStatus) -> Bool {
  case status {
    Labelled | Packed | Dispatched | Delivered | Lost -> True
    Labelling | LabelRefused | Cancelled -> False
  }
}

type Always =
  Rule(fn(Data, OwnPast(Event)) -> Bool)

pub fn every_rate_is_0_to_the_most_a_fee_can_be() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.rates, satisfying: fn(_method, fee) {
      fee >= 0 && fee <= max_fee
    })
  })
}

pub fn every_shipment_has_a_line() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.shipments, satisfying: fn(_order, shipment) {
      bag.size(shipment.lines) >= 1
    })
  })
}

pub fn every_shipped_quantity_is_positive() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.shipments, satisfying: fn(_order, shipment) {
      bag.all(shipment.lines, satisfying: fn(line) { line.quantity > 0 })
    })
  })
}

pub fn a_labelled_shipment_has_a_tracking_number() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.shipments, satisfying: fn(_order, shipment) {
      !has_label(shipment.status) || shipment.tracking != None
    })
  })
}

pub fn a_shipment_waiting_for_a_label_has_no_tracking_number() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.shipments, satisfying: fn(_order, shipment) {
      case shipment.status {
        Labelling | LabelRefused -> shipment.tracking == None
        _ -> True
      }
    })
  })
}

pub fn a_packed_shipment_names_its_packer() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.shipments, satisfying: fn(_order, shipment) {
      case shipment.status {
        Packed | Dispatched | Delivered -> shipment.packed_by != ""
        _ -> True
      }
    })
  })
}

pub fn every_shipment_asked_for_a_label() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.shipments, satisfying: fn(_order, shipment) {
      shipment.label_attempts >= 1
    })
  })
}

pub fn every_return_is_of_a_delivered_shipment() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.returns, satisfying: fn(order, _parcel) {
      case table.get(data.shipments, order) {
        Ok(shipment) -> shipment.status == Delivered
        Error(Nil) -> False
      }
    })
  })
}

pub fn a_sent_return_label_has_a_tracking_number() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.returns, satisfying: fn(_order, parcel) {
      case parcel.status, parcel.tracking {
        AwaitingReturnLabel, None -> True
        AwaitingReturnLabel, Some(_) -> False
        _, Some(_) -> True
        _, None -> False
      }
    })
  })
}

pub fn each_parcel_handed_over_travels_or_has_ended() -> Always {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    bag.all(own.events, satisfying: fn(event) {
      case event.message {
        ParcelHandedOver(order:, attempt:, lost_by:, ..) ->
          lost_by == instant.add(event.at, time_to_deliver())
          && {
            has_ended(own, order, attempt)
            || case table.get(data.shipments, order) {
              Ok(found) ->
                found.status == Dispatched
                && found.label_attempts == attempt
                && found.lost_by == lost_by
              Error(Nil) -> False
            }
          }
        _ -> True
      }
    })
  })
}

pub fn has_ended(own: OwnPast(Event), parcel: Id, number: Int) -> Bool {
  bag.any(own.events, satisfying: fn(event) {
    case event.message {
      DeliveryConfirmed(order:, attempt:)
      | ParcelReportedLost(order:, attempt:) ->
        order == parcel && attempt == number
      _ -> False
    }
  })
}

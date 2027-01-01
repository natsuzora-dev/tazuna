//// Shipping's commands, with what they are asked and why they refuse.

import gleam/option.{None}
import shop/shared.{
  type Address, type Caller, type ShippingMethod, Staff, Warehouse, is_complete,
  max_fee, refuse,
}
import shop/shipping/state.{
  type Data, type Event, type Shipment, AddressCorrected, LabelRefused,
  LabelRequested, LabelRetried, Labelled, Labelling, Lost, Packed,
  ParcelHandedOver, RateChanged, Shipment, ShipmentPacked, ShipmentReshipped,
}
import tazuna.{type Ask, type Change, type Id, type Input, type Rule, type Step}
import tazuna/instant
import tazuna/table

pub type Refusal {
  NoSuchShipment
  NotLabelled
  NotPacked
  NotLost
  NotRefused
  AlreadyDispatched
  AlreadyReshipped
}

pub type Packing {
  Packing(order: Id, packer: String)
}

pub type AddressFix {
  AddressFix(order: Id, address: Address)
}

pub type NewRate {
  NewRate(method: ShippingMethod, fee: Int)
}

/// Asks the carrier for a label for the shipment.
pub fn buy_label(order: Id, shipment: Shipment) -> Event {
  LabelRequested(
    order:,
    address: shipment.address,
    method: shipment.method,
    lines: shipment.lines,
  )
}

pub fn pack_shipment() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Warehouse },
    requires: [packer_is_named()],
    events: fn(data: Data, ask: Ask(Caller, Packing), _step) {
      let Packing(order:, packer:) = ask.what
      use found <- table.lookup(data.shipments, order, or: NoSuchShipment)
      use <- refuse(unless: found.status == Labelled, with: NotLabelled)
      Ok([ShipmentPacked(order:, packer:)])
    },
    ensures: [],
  )
}

fn packer_is_named() -> Rule(fn(Packing) -> Bool) {
  tazuna.rule(fn(new: Packing) { new.packer != "" })
}

pub fn dispatch_shipment() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Warehouse },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), step: Step) {
      use found <- table.lookup(data.shipments, ask.what, or: NoSuchShipment)
      use <- refuse(unless: found.status == Packed, with: NotPacked)
      Ok([
        ParcelHandedOver(
          order: ask.what,
          attempt: found.label_attempts,
          tracking: found.tracking,
          at: step.now,
          lost_by: instant.add(step.now, state.time_to_deliver()),
        ),
      ])
    },
    ensures: [a_dispatched_parcel_has_a_tracking_number()],
  )
}

fn a_dispatched_parcel_has_a_tracking_number() -> Rule(
  fn(Change(Data), Ask(Caller, Id), Step) -> Bool,
) {
  tazuna.rule(fn(data: Change(Data), ask: Ask(Caller, Id), _step) {
    case table.get(data.after.shipments, ask.what) {
      Ok(found) -> found.tracking != None
      Error(Nil) -> False
    }
  })
}

pub fn retry_label() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), _step) {
      use found <- table.lookup(data.shipments, ask.what, or: NoSuchShipment)
      use <- refuse(unless: found.status == LabelRefused, with: NotRefused)
      Ok([LabelRetried(order: ask.what), buy_label(ask.what, found)])
    },
    ensures: [],
  )
}

pub fn correct_address() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [address_is_complete()],
    events: fn(data: Data, ask: Ask(Caller, AddressFix), _step) {
      let AddressFix(order:, address:) = ask.what
      use found <- table.lookup(data.shipments, order, or: NoSuchShipment)
      case found.status {
        LabelRefused | Labelled | Packed ->
          Ok([
            AddressCorrected(order:, address:),
            buy_label(order, Shipment(..found, address:)),
          ])
        Labelling -> Error(NotLabelled)
        _ -> Error(AlreadyDispatched)
      }
    },
    ensures: [],
  )
}

fn address_is_complete() -> Rule(fn(AddressFix) -> Bool) {
  tazuna.rule(fn(new: AddressFix) { is_complete(new.address) })
}

pub fn set_rate() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [fee_is_0_to_the_most_a_fee_can_be()],
    events: fn(_data: Data, ask: Ask(Caller, NewRate), _step) -> Result(
      List(Event),
      Refusal,
    ) {
      Ok([RateChanged(method: ask.what.method, fee: ask.what.fee)])
    },
    ensures: [],
  )
}

fn fee_is_0_to_the_most_a_fee_can_be() -> Rule(fn(NewRate) -> Bool) {
  tazuna.rule(fn(new: NewRate) { new.fee >= 0 && new.fee <= max_fee })
}

pub fn reship_lost() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), _step) {
      use found <- table.lookup(data.shipments, ask.what, or: NoSuchShipment)
      use <- refuse(unless: found.status == Lost, with: NotLost)
      use <- refuse(unless: !found.reshipped, with: AlreadyReshipped)
      Ok([ShipmentReshipped(order: ask.what), buy_label(ask.what, found)])
    },
    ensures: [],
  )
}

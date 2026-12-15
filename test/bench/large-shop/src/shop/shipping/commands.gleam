//// Shipping's commands, with the inputs they take and the rejections they give.

import gleam/option
import shop/caller
import shop/orders
import shop/shipping
import shop/shipping/state
import tazuna
import tazuna/bag
import tazuna/table

pub type Rejection {
  AlreadyShipping
  NothingToShip
  NoSuchShipment
  NotLabelled
  NotPacked
  NotDispatched
  NotDelivered
  NotLost
  NotRefused
  AlreadyDispatched
  AlreadyReshipped
  UnknownTracking
  ReturnExists
  NoSuchReturn
  ReturnLabelNotSent
}

pub type NewShipment {
  NewShipment(
    order: tazuna.Id,
    address: orders.Address,
    method: orders.ShippingMethod,
    lines: bag.Bag(orders.Line),
  )
}

pub type TrackingNotice {
  TrackingNotice(order: tazuna.Id, tracking: String)
}

pub type ReturnStart {
  ReturnStart(order: tazuna.Id, from: orders.Address)
}

pub type Packing {
  Packing(order: tazuna.Id, packer: String)
}

pub type AddressFix {
  AddressFix(order: tazuna.Id, address: orders.Address)
}

pub type NewRate {
  NewRate(method: orders.ShippingMethod, fee: Int)
}

/// Opens a shipment for a paid order. The order comes from outside, so its
/// lines are checked here rather than trusted.
pub fn create_shipment() -> tazuna.OwnCommand(
  shipping.Data,
  state.Event,
  NewShipment,
  Rejection,
) {
  tazuna.own_command(
    validates: [],
    decide: fn(ctx: tazuna.OwnCommandContext(shipping.Data, NewShipment)) {
      let NewShipment(order:, address:, method:, lines:) = ctx.payload
      use <- tazuna.require(
        table.get(ctx.data.shipments, order) == Error(Nil),
        or: AlreadyShipping,
      )
      use <- tazuna.require(
        bag.size(lines) >= 1
          && bag.all(lines, satisfying: fn(line) { line.quantity > 0 }),
        or: NothingToShip,
      )
      Ok([state.ShipmentCreated(order:, address:, method:, lines:)])
    },
    ensures: [],
  )
}

fn shipment_of(
  data: shipping.Data,
  order: tazuna.Id,
  then: fn(shipping.Shipment) -> Result(List(state.Event), Rejection),
) -> Result(List(state.Event), Rejection) {
  use found <- table.lookup(data.shipments, order, or: NoSuchShipment)
  then(found)
}

pub fn cancel_shipment() -> tazuna.OwnCommand(
  shipping.Data,
  state.Event,
  tazuna.Id,
  Rejection,
) {
  tazuna.own_command(
    validates: [],
    decide: fn(ctx: tazuna.OwnCommandContext(shipping.Data, tazuna.Id)) {
      use found <- shipment_of(ctx.data, ctx.payload)
      case found.status {
        shipping.Labelling
        | shipping.LabelRefused
        | shipping.Labelled
        | shipping.Packed -> Ok([state.ShipmentCancelled(order: ctx.payload)])
        _ -> Error(AlreadyDispatched)
      }
    },
    ensures: [],
  )
}

/// Records the carrier's delivery scan. The scan comes from outside, so its
/// tracking number must be the shipment's.
pub fn confirm_delivery() -> tazuna.OwnCommand(
  shipping.Data,
  state.Event,
  TrackingNotice,
  Rejection,
) {
  tazuna.own_command(
    validates: [],
    decide: fn(ctx: tazuna.OwnCommandContext(shipping.Data, TrackingNotice)) {
      let TrackingNotice(order:, tracking:) = ctx.payload
      use found <- shipment_of(ctx.data, order)
      use <- tazuna.require(
        found.status == shipping.Dispatched,
        or: NotDispatched,
      )
      use <- tazuna.require(
        found.tracking == option.Some(tracking),
        or: UnknownTracking,
      )
      Ok([state.DeliveryConfirmed(order:)])
    },
    ensures: [],
  )
}

pub fn report_lost() -> tazuna.OwnCommand(
  shipping.Data,
  state.Event,
  tazuna.Id,
  Rejection,
) {
  tazuna.own_command(
    validates: [],
    decide: fn(ctx: tazuna.OwnCommandContext(shipping.Data, tazuna.Id)) {
      use found <- shipment_of(ctx.data, ctx.payload)
      use <- tazuna.require(
        found.status == shipping.Dispatched,
        or: NotDispatched,
      )
      Ok([state.ParcelReportedLost(order: ctx.payload)])
    },
    ensures: [],
  )
}

pub fn start_return() -> tazuna.OwnCommand(
  shipping.Data,
  state.Event,
  ReturnStart,
  Rejection,
) {
  tazuna.own_command(
    validates: [],
    decide: fn(ctx: tazuna.OwnCommandContext(shipping.Data, ReturnStart)) {
      let ReturnStart(order:, from:) = ctx.payload
      use found <- shipment_of(ctx.data, order)
      use <- tazuna.require(
        found.status == shipping.Delivered,
        or: NotDelivered,
      )
      use <- tazuna.require(
        table.get(ctx.data.returns, order) == Error(Nil),
        or: ReturnExists,
      )
      Ok([state.ReturnLabelRequested(order:, from:)])
    },
    ensures: [],
  )
}

/// Checks in a returned parcel on the carrier's scan at the warehouse.
pub fn check_in_return() -> tazuna.OwnCommand(
  shipping.Data,
  state.Event,
  TrackingNotice,
  Rejection,
) {
  tazuna.own_command(
    validates: [],
    decide: fn(ctx: tazuna.OwnCommandContext(shipping.Data, TrackingNotice)) {
      let TrackingNotice(order:, tracking:) = ctx.payload
      use parcel <- table.lookup(ctx.data.returns, order, or: NoSuchReturn)
      use <- tazuna.require(
        parcel.status == shipping.ReturnLabelSent,
        or: ReturnLabelNotSent,
      )
      use <- tazuna.require(
        parcel.tracking == option.Some(tracking),
        or: UnknownTracking,
      )
      Ok([state.ReturnCheckedIn(order:)])
    },
    ensures: [],
  )
}

pub fn pack_shipment() -> tazuna.Command(
  shipping.Data,
  state.Event,
  caller.Caller,
  Packing,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Warehouse, []),
    validates: [
      tazuna.rule("packer_is_named", fn(payload: Packing) {
        payload.packer != ""
      }),
    ],
    decide: fn(
      ctx: tazuna.CommandContext(shipping.Data, caller.Caller, Packing),
    ) {
      use found <- shipment_of(ctx.data, ctx.payload.order)
      use <- tazuna.require(found.status == shipping.Labelled, or: NotLabelled)
      Ok([
        state.ShipmentPacked(
          order: ctx.payload.order,
          packer: ctx.payload.packer,
        ),
      ])
    },
    ensures: [],
  )
}

pub fn dispatch_shipment() -> tazuna.Command(
  shipping.Data,
  state.Event,
  caller.Caller,
  tazuna.Id,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Warehouse, []),
    validates: [],
    decide: fn(
      ctx: tazuna.CommandContext(shipping.Data, caller.Caller, tazuna.Id),
    ) {
      use found <- shipment_of(ctx.data, ctx.payload)
      use <- tazuna.require(found.status == shipping.Packed, or: NotPacked)
      Ok([state.ParcelHandedOver(order: ctx.payload)])
    },
    ensures: [
      tazuna.rule(
        "a_dispatched_parcel_has_a_tracking_number",
        fn(after: tazuna.After(shipping.Data, caller.Caller, tazuna.Id)) {
          case table.get(after.data.shipments, after.ctx.payload) {
            Ok(found) -> found.tracking != option.None
            Error(Nil) -> False
          }
        },
      ),
    ],
  )
}

pub fn retry_label() -> tazuna.Command(
  shipping.Data,
  state.Event,
  caller.Caller,
  tazuna.Id,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Staff, []),
    validates: [],
    decide: fn(
      ctx: tazuna.CommandContext(shipping.Data, caller.Caller, tazuna.Id),
    ) {
      use found <- shipment_of(ctx.data, ctx.payload)
      use <- tazuna.require(
        found.status == shipping.LabelRefused,
        or: NotRefused,
      )
      Ok([state.LabelRetried(order: ctx.payload)])
    },
    ensures: [],
  )
}

pub fn correct_address() -> tazuna.Command(
  shipping.Data,
  state.Event,
  caller.Caller,
  AddressFix,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Staff, []),
    validates: [
      tazuna.rule("address_is_complete", fn(payload: AddressFix) {
        payload.address.name != ""
        && payload.address.street != ""
        && payload.address.city != ""
      }),
    ],
    decide: fn(
      ctx: tazuna.CommandContext(shipping.Data, caller.Caller, AddressFix),
    ) {
      let AddressFix(order:, address:) = ctx.payload
      use found <- shipment_of(ctx.data, order)
      case found.status {
        shipping.LabelRefused | shipping.Labelled | shipping.Packed ->
          Ok([state.AddressCorrected(order:, address:)])
        shipping.Labelling -> Error(NotLabelled)
        _ -> Error(AlreadyDispatched)
      }
    },
    ensures: [],
  )
}

pub fn set_rate() -> tazuna.Command(
  shipping.Data,
  state.Event,
  caller.Caller,
  NewRate,
  tazuna.Never,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Staff, []),
    validates: [
      tazuna.rule("fee_is_0_to_the_most_a_fee_can_be", fn(payload: NewRate) {
        payload.fee >= 0 && payload.fee <= state.max_fee
      }),
    ],
    decide: fn(
      ctx: tazuna.CommandContext(shipping.Data, caller.Caller, NewRate),
    ) {
      Ok([state.RateChanged(method: ctx.payload.method, fee: ctx.payload.fee)])
    },
    ensures: [],
  )
}

pub fn reship_lost() -> tazuna.Command(
  shipping.Data,
  state.Event,
  caller.Caller,
  tazuna.Id,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Staff, []),
    validates: [],
    decide: fn(
      ctx: tazuna.CommandContext(shipping.Data, caller.Caller, tazuna.Id),
    ) {
      use found <- shipment_of(ctx.data, ctx.payload)
      use <- tazuna.require(found.status == shipping.Lost, or: NotLost)
      use <- tazuna.require(!found.reshipped, or: AlreadyReshipped)
      Ok([state.ShipmentReshipped(order: ctx.payload)])
    },
    ensures: [],
  )
}

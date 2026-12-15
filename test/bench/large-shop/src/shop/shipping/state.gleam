//// The events that write shipping's data, and the rules the data keep.

import gleam/option
import shop/carrier
import shop/orders
import shop/shipping
import tazuna
import tazuna/bag
import tazuna/duration
import tazuna/instant
import tazuna/table

pub type Event {
  ShipmentCreated(
    order: tazuna.Id,
    address: orders.Address,
    method: orders.ShippingMethod,
    lines: bag.Bag(orders.Line),
  )
  LabelBought(order: tazuna.Id, tracking: String)
  LabelFailed(order: tazuna.Id)
  LabelRetried(order: tazuna.Id)
  AddressCorrected(order: tazuna.Id, address: orders.Address)
  ShipmentPacked(order: tazuna.Id, packer: String)
  ParcelHandedOver(order: tazuna.Id)
  DeliveryConfirmed(order: tazuna.Id)
  ParcelReportedLost(order: tazuna.Id)
  ShipmentCancelled(order: tazuna.Id)
  ShipmentReshipped(order: tazuna.Id)
  RateChanged(method: orders.ShippingMethod, fee: Int)
  ReturnLabelRequested(order: tazuna.Id, from: orders.Address)
  ReturnLabelSent(order: tazuna.Id, tracking: String)
  ReturnCheckedIn(order: tazuna.Id)
  OrderNews(news: orders.OrderEvent)
  AfterSaleNews(news: orders.AfterSaleEvent)
  TrackingNews(news: carrier.TrackingEvent)
}

pub const max_fee: Int = 100_000

/// How long a dispatched parcel may go without a delivery scan before it
/// counts as lost.
pub fn time_to_deliver() -> duration.Duration {
  duration.hours(336)
}

pub fn apply(
  ctx: tazuna.ApplyContext(shipping.Data),
  event: Event,
) -> shipping.Data {
  let data = ctx.data
  case event {
    ShipmentCreated(order:, address:, method:, lines:) ->
      shipping.Data(
        ..data,
        shipments: table.insert(
          data.shipments,
          order,
          shipping.Shipment(
            address:,
            method:,
            lines:,
            status: shipping.Labelling,
            tracking: option.None,
            label_attempts: 1,
            packed_by: "",
            dispatched_at: ctx.now,
            lost_by: ctx.now,
            reshipped: False,
          ),
        ),
      )
    LabelBought(order:, tracking:) ->
      update(data, order, fn(shipment) {
        case shipment.status {
          shipping.Labelling ->
            shipping.Shipment(
              ..shipment,
              status: shipping.Labelled,
              tracking: option.Some(tracking),
            )
          _ -> shipment
        }
      })
    LabelFailed(order:) ->
      update(data, order, fn(shipment) {
        case shipment.status {
          shipping.Labelling ->
            shipping.Shipment(..shipment, status: shipping.LabelRefused)
          _ -> shipment
        }
      })
    LabelRetried(order:) -> relabel(data, order, fn(shipment) { shipment })
    AddressCorrected(order:, address:) ->
      relabel(data, order, fn(shipment) {
        shipping.Shipment(..shipment, address:)
      })
    ShipmentPacked(order:, packer:) ->
      update(data, order, fn(shipment) {
        shipping.Shipment(
          ..shipment,
          status: shipping.Packed,
          packed_by: packer,
        )
      })
    ParcelHandedOver(order:) ->
      update(data, order, fn(shipment) {
        shipping.Shipment(
          ..shipment,
          status: shipping.Dispatched,
          dispatched_at: ctx.now,
          lost_by: instant.add(ctx.now, time_to_deliver()),
        )
      })
    DeliveryConfirmed(order:) -> set_status(data, order, shipping.Delivered)
    ParcelReportedLost(order:) -> set_status(data, order, shipping.Lost)
    ShipmentCancelled(order:) -> set_status(data, order, shipping.Cancelled)
    ShipmentReshipped(order:) ->
      relabel(data, order, fn(shipment) {
        shipping.Shipment(..shipment, reshipped: True)
      })
    RateChanged(method:, fee:) ->
      shipping.Data(..data, rates: table.insert(data.rates, method, fee))
    ReturnLabelRequested(order:, from:) ->
      case table.get(data.shipments, order) {
        Ok(shipment) ->
          shipping.Data(
            ..data,
            returns: table.insert(
              data.returns,
              order,
              shipping.ReturnParcel(
                from:,
                lines: shipment.lines,
                status: shipping.AwaitingReturnLabel,
                tracking: option.None,
              ),
            ),
          )
        Error(Nil) -> data
      }
    ReturnLabelSent(order:, tracking:) ->
      update_return(data, order, fn(parcel) {
        case parcel.status {
          shipping.AwaitingReturnLabel ->
            shipping.ReturnParcel(
              ..parcel,
              status: shipping.ReturnLabelSent,
              tracking: option.Some(tracking),
            )
          _ -> parcel
        }
      })
    ReturnCheckedIn(order:) ->
      update_return(data, order, fn(parcel) {
        shipping.ReturnParcel(..parcel, status: shipping.ReturnArrived)
      })
    OrderNews(..) | AfterSaleNews(..) | TrackingNews(..) -> data
  }
}

/// Asks the carrier for a new label: the shipment waits for it with no
/// tracking number and no packer.
fn relabel(
  data: shipping.Data,
  order: tazuna.Id,
  change: fn(shipping.Shipment) -> shipping.Shipment,
) -> shipping.Data {
  update(data, order, fn(shipment) {
    let shipment = change(shipment)
    shipping.Shipment(
      ..shipment,
      status: shipping.Labelling,
      tracking: option.None,
      packed_by: "",
      label_attempts: shipment.label_attempts + 1,
    )
  })
}

fn set_status(
  data: shipping.Data,
  order: tazuna.Id,
  status: shipping.ShipmentStatus,
) -> shipping.Data {
  update(data, order, fn(shipment) { shipping.Shipment(..shipment, status:) })
}

fn update(
  data: shipping.Data,
  order: tazuna.Id,
  change: fn(shipping.Shipment) -> shipping.Shipment,
) -> shipping.Data {
  case table.get(data.shipments, order) {
    Ok(found) ->
      shipping.Data(
        ..data,
        shipments: table.insert(data.shipments, order, change(found)),
      )
    Error(Nil) -> data
  }
}

fn update_return(
  data: shipping.Data,
  order: tazuna.Id,
  change: fn(shipping.ReturnParcel) -> shipping.ReturnParcel,
) -> shipping.Data {
  case table.get(data.returns, order) {
    Ok(found) ->
      shipping.Data(
        ..data,
        returns: table.insert(data.returns, order, change(found)),
      )
    Error(Nil) -> data
  }
}

pub fn has_label(status: shipping.ShipmentStatus) -> Bool {
  case status {
    shipping.Labelled
    | shipping.Packed
    | shipping.Dispatched
    | shipping.Delivered
    | shipping.Lost -> True
    shipping.Labelling | shipping.LabelRefused | shipping.Cancelled -> False
  }
}

pub fn invariants() -> List(tazuna.Rule(shipping.Data)) {
  [
    tazuna.rule(
      "every_rate_is_0_to_the_most_a_fee_can_be",
      fn(data: shipping.Data) {
        table.all(data.rates, satisfying: fn(_method, fee) {
          fee >= 0 && fee <= max_fee
        })
      },
    ),
    tazuna.rule("every_shipment_has_a_line", fn(data: shipping.Data) {
      table.all(data.shipments, satisfying: fn(_order, shipment) {
        bag.size(shipment.lines) >= 1
      })
    }),
    tazuna.rule("every_shipped_quantity_is_positive", fn(data: shipping.Data) {
      table.all(data.shipments, satisfying: fn(_order, shipment) {
        bag.all(shipment.lines, satisfying: fn(line) { line.quantity > 0 })
      })
    }),
    tazuna.rule(
      "a_labelled_shipment_has_a_tracking_number",
      fn(data: shipping.Data) {
        table.all(data.shipments, satisfying: fn(_order, shipment) {
          case has_label(shipment.status), shipment.tracking {
            True, option.Some(_) -> True
            True, option.None -> False
            False, _ -> True
          }
        })
      },
    ),
    tazuna.rule(
      "a_shipment_waiting_for_a_label_has_no_tracking_number",
      fn(data: shipping.Data) {
        table.all(data.shipments, satisfying: fn(_order, shipment) {
          case shipment.status {
            shipping.Labelling | shipping.LabelRefused ->
              shipment.tracking == option.None
            _ -> True
          }
        })
      },
    ),
    tazuna.rule("a_packed_shipment_names_its_packer", fn(data: shipping.Data) {
      table.all(data.shipments, satisfying: fn(_order, shipment) {
        case shipment.status {
          shipping.Packed | shipping.Dispatched | shipping.Delivered ->
            shipment.packed_by != ""
          _ -> True
        }
      })
    }),
    tazuna.rule("every_shipment_asked_for_a_label", fn(data: shipping.Data) {
      table.all(data.shipments, satisfying: fn(_order, shipment) {
        shipment.label_attempts >= 1
      })
    }),
    tazuna.rule(
      "every_return_is_of_a_delivered_shipment",
      fn(data: shipping.Data) {
        table.all(data.returns, satisfying: fn(order, _parcel) {
          case table.get(data.shipments, order) {
            Ok(shipment) -> shipment.status == shipping.Delivered
            Error(Nil) -> False
          }
        })
      },
    ),
    tazuna.rule(
      "a_sent_return_label_has_a_tracking_number",
      fn(data: shipping.Data) {
        table.all(data.returns, satisfying: fn(_order, parcel) {
          case parcel.status, parcel.tracking {
            shipping.AwaitingReturnLabel, option.None -> True
            shipping.AwaitingReturnLabel, option.Some(_) -> False
            _, option.Some(_) -> True
            _, option.None -> False
          }
        })
      },
    ),
  ]
}

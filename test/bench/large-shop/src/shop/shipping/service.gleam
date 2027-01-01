//// Shipping: buys a label for each paid order, tracks the parcel to the
//// customer, and brings returns back to the warehouse.

import gleam/option.{type Option, None, Some}
import shop/carrier.{
  type LabelReply, type ReturnLabelReply, type TrackingEvent, LabelRequest,
  LabelSold, ParcelDelivered, ParcelLost, ReturnLabelRequest, ReturnLabelSold,
  ReturnParcelArrived,
}
import shop/mailer.{Mail, ParcelOverdue}
import shop/orders.{
  type AfterSaleEvent, type OrderEvent, OrderWithdrawn, ReturnApproved,
  ShipmentDue,
}
import shop/shipping.{
  RateSet, ReturnReceived, ShipmentDelivered, ShipmentDispatched, ShipmentLost,
}
import shop/shipping/commands
import shop/shipping/queries
import shop/shipping/state.{
  type Data, type Event, type Shipment, AwaitingReturnLabel, Data, Delivered,
  DeliveryConfirmed, Dispatched, LabelBought, LabelFailed, LabelRefused,
  LabelRequested, Labelled, Labelling, Packed, ParcelHandedOver,
  ParcelReportedLost, RateChanged, ReturnCheckedIn, ReturnLabelRequested,
  ReturnLabelSent, ReturnLabelled, ReturnParcel, Shipment, ShipmentCancelled,
  ShipmentCreated, has_ended, lateness_bound, time_to_deliver,
}
import tazuna.{
  type Deadline, type Id, type Input, type Output, type OwnPast, type Row,
  type Service, type Step, AtMost, NoLimit,
}
import tazuna/bag
import tazuna/duration
import tazuna/instant.{type Instant}
import tazuna/table

pub fn service() -> Service {
  tazuna.service(
    "shipping",
    start: Data(
      shipments: table.new(),
      returns: table.new(),
      rates: table.new(),
    ),
    apply: state.apply,
    inputs: [
      commands.pack_shipment(),
      commands.dispatch_shipment(),
      commands.retry_label(),
      commands.correct_address(),
      commands.set_rate(),
      commands.reship_lost(),
      queries.shipment_status(),
      queries.tracking_number(),
      queries.rate_for(),
      queries.parcels_in_transit(),
      hear_order(),
      hear_after_sale(),
      hear_label(),
      hear_return_label(),
      hear_tracking(),
      parcel_is_overdue(),
    ],
    outputs: [
      tell_shipments(),
      tell_returns(),
      tell_rates(),
      ask_label(),
      ask_return_label(),
      mail_staff(),
    ],
    always: [
      state.every_rate_is_0_to_the_most_a_fee_can_be(),
      state.every_shipment_has_a_line(),
      state.every_shipped_quantity_is_positive(),
      state.a_labelled_shipment_has_a_tracking_number(),
      state.a_shipment_waiting_for_a_label_has_no_tracking_number(),
      state.a_packed_shipment_names_its_packer(),
      state.every_shipment_asked_for_a_label(),
      state.every_return_is_of_a_delivered_shipment(),
      state.a_sent_return_label_has_a_tracking_number(),
      state.each_parcel_handed_over_travels_or_has_ended(),
    ],
    deadlines: [],
    own_deadlines: [
      a_dispatched_parcel_is_delivered_or_reported_lost_in_time(),
    ],
  )
}

/// Opens a shipment for a paid order, and cancels it when the order is
/// withdrawn before it leaves.
fn hear_order() -> Input(Data, Event) {
  tazuna.on_message(
    from: orders.order_events(),
    late_by: NoLimit,
    events: fn(data: Data, news: OrderEvent, step: Step) {
      case news {
        ShipmentDue(order:, address:, method:, lines:) -> {
          let is_new = table.get(data.shipments, order) == Error(Nil)
          let can_ship =
            bag.size(lines) >= 1
            && bag.all(lines, satisfying: fn(line) { line.quantity > 0 })
          case is_new && can_ship {
            True -> [
              ShipmentCreated(order:, address:, method:, lines:, at: step.now),
              LabelRequested(order:, address:, method:, lines:),
            ]
            False -> []
          }
        }
        OrderWithdrawn(order:) ->
          case table.get(data.shipments, order) {
            Ok(Shipment(status: Labelling, ..))
            | Ok(Shipment(status: LabelRefused, ..))
            | Ok(Shipment(status: Labelled, ..))
            | Ok(Shipment(status: Packed, ..)) -> [ShipmentCancelled(order:)]
            _ -> []
          }
        _ -> []
      }
    },
  )
}

fn hear_after_sale() -> Input(Data, Event) {
  tazuna.on_message(
    from: orders.after_sale_events(),
    late_by: NoLimit,
    events: fn(data: Data, news: AfterSaleEvent, _step) {
      case news {
        ReturnApproved(order:, from:) ->
          case
            table.get(data.shipments, order),
            table.get(data.returns, order)
          {
            Ok(Shipment(status: Delivered, lines:, ..)), Error(Nil) -> [
              ReturnLabelRequested(order:, from:, lines:),
            ]
            _, _ -> []
          }
        _ -> []
      }
    },
  )
}

fn hear_label() -> Input(Data, Event) {
  tazuna.on_message(
    from: carrier.label_replies(),
    late_by: NoLimit,
    events: fn(data: Data, reply: LabelReply, _step) {
      let order = reply.asked.order
      case table.get(data.shipments, order), reply {
        Ok(Shipment(status: Labelling, ..)), LabelSold(tracking:, ..) -> [
          LabelBought(order:, tracking:),
        ]
        Ok(Shipment(status: Labelling, ..)), _ -> [LabelFailed(order:)]
        _, _ -> []
      }
    },
  )
}

fn hear_return_label() -> Input(Data, Event) {
  tazuna.on_message(
    from: carrier.return_label_replies(),
    late_by: NoLimit,
    events: fn(data: Data, reply: ReturnLabelReply, _step) {
      let order = reply.asked.order
      case table.get(data.returns, order), reply {
        Ok(ReturnParcel(status: AwaitingReturnLabel, ..)),
          ReturnLabelSold(tracking:, ..)
        -> [ReturnLabelSent(order:, tracking:)]
        _, _ -> []
      }
    },
  )
}

/// A scan comes from outside, so its tracking number must be the parcel's.
fn hear_tracking() -> Input(Data, Event) {
  tazuna.on_message(
    from: carrier.tracking_events(),
    late_by: NoLimit,
    events: fn(data: Data, news: TrackingEvent, _step) {
      case news {
        ParcelDelivered(order:, tracking:) ->
          case table.get(data.shipments, order) {
            Ok(
              Shipment(status: Dispatched, label_attempts: attempt, ..) as found,
            )
              if found.tracking == Some(tracking)
            -> [DeliveryConfirmed(order:, attempt:)]
            _ -> []
          }
        ParcelLost(order:, ..) ->
          case table.get(data.shipments, order) {
            Ok(Shipment(status: Dispatched, label_attempts: attempt, ..)) -> [
              ParcelReportedLost(order:, attempt:),
            ]
            _ -> []
          }
        ReturnParcelArrived(order:, tracking:) ->
          case table.get(data.returns, order) {
            Ok(ReturnParcel(status: ReturnLabelled, lines:, ..) as parcel)
              if parcel.tracking == Some(tracking)
            -> [ReturnCheckedIn(order:, lines:)]
            _ -> []
          }
      }
    },
  )
}

/// Reports a dispatched parcel lost when no delivery scan comes in time.
fn parcel_is_overdue() -> Input(Data, Event) {
  tazuna.on_timer(
    rows: fn(data: Data) { data.shipments },
    due: fn(shipment: Shipment) -> Option(Instant) {
      case shipment.status {
        Dispatched -> Some(shipment.lost_by)
        _ -> None
      }
    },
    late_by: AtMost(lateness_bound()),
    events: fn(_data, row: Row(Id, Shipment), _step) {
      [
        ParcelReportedLost(order: row.key, attempt: row.value.label_attempts),
      ]
    },
  )
}

fn tell_shipments() -> Output(Data, Event) {
  tazuna.send(
    to: shipping.shipment_events(),
    messages: fn(event) {
      bag.from_list(case event {
        ParcelHandedOver(order:, tracking: Some(tracking), ..) -> [
          ShipmentDispatched(order:, tracking:),
        ]
        DeliveryConfirmed(order:, ..) -> [ShipmentDelivered(order:)]
        ParcelReportedLost(order:, ..) -> [ShipmentLost(order:)]
        _ -> []
      })
    },
    promises: [],
  )
}

fn tell_returns() -> Output(Data, Event) {
  tazuna.send(
    to: shipping.return_parcel_events(),
    messages: fn(event) {
      bag.from_list(case event {
        ReturnCheckedIn(order:, lines:) -> [ReturnReceived(order:, lines:)]
        _ -> []
      })
    },
    promises: [],
  )
}

fn tell_rates() -> Output(Data, Event) {
  tazuna.send(
    to: shipping.rate_events(),
    messages: fn(event) {
      bag.from_list(case event {
        RateChanged(method:, fee:) -> [RateSet(method:, fee:)]
        _ -> []
      })
    },
    promises: [],
  )
}

fn ask_label() -> Output(Data, Event) {
  tazuna.send(
    to: carrier.label_requests(),
    messages: fn(event) {
      bag.from_list(case event {
        LabelRequested(order:, address:, method:, lines:) -> [
          LabelRequest(order:, address:, method:, lines:),
        ]
        _ -> []
      })
    },
    promises: [],
  )
}

fn ask_return_label() -> Output(Data, Event) {
  tazuna.send(
    to: carrier.return_label_requests(),
    messages: fn(event) {
      bag.from_list(case event {
        ReturnLabelRequested(order:, from:, ..) -> [
          ReturnLabelRequest(order:, from:),
        ]
        _ -> []
      })
    },
    promises: [],
  )
}

fn mail_staff() -> Output(Data, Event) {
  tazuna.send(
    to: mailer.parcel_mails(),
    messages: fn(event) {
      bag.from_list(case event {
        ParcelReportedLost(order:, ..) -> [
          Mail(to: mailer.staff_inbox, about: ParcelOverdue(order:)),
        ]
        _ -> []
      })
    },
    promises: [],
  )
}

fn a_dispatched_parcel_is_delivered_or_reported_lost_in_time() -> Deadline(
  OwnPast(Event),
) {
  tazuna.deadline(
    after: tazuna.own_events(),
    by: fn(event, at) {
      case event {
        ParcelHandedOver(..) ->
          Some(instant.add(
            at,
            duration.add(time_to_deliver(), lateness_bound()),
          ))
        _ -> None
      }
    },
    done: fn(event, own) {
      case event {
        ParcelHandedOver(order:, attempt:, ..) -> has_ended(own, order, attempt)
        _ -> True
      }
    },
  )
}

//// Shipping: once an order is paid, shipping books a parcel with the carrier
//// and follows the carrier's scans. A parcel not delivered five days after
//// booking is reported late, and the customer hears about it.

import gleam/option.{type Option, None, Some}
import shop/carrier.{
  type BookingReply, type Scan, Booked, CarrierBusy, NotBooked, Parcel,
  Unserviceable,
}
import shop/mailer.{Mail}
import shop/orders.{type OrderCancelled, type OrderPlaced}
import shop/payments.{type PaymentOutcome, ChargeCaptured}
import shop/shared.{type Caller, Customer, Staff, refuse}
import shop/shipping.{ParcelDelivered, ParcelReturned}
import tazuna.{
  type Ask, type Change, type Deadline, type Id, type Input, type Output,
  type OwnPast, type Row, type Rule, type Service, type Step, AtMost, NoLimit,
}
import tazuna/bag.{type Bag}
import tazuna/duration
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

pub type Data {
  Data(shipments: Table(Id, Shipment))
}

pub type Shipment {
  Shipment(
    email: String,
    address: String,
    items: Int,
    state: ShipState,
    tracking: Option(String),
    late_at: Instant,
    reported_late: Bool,
  )
}

pub type ShipState {
  Pending
  Booking
  Stuck
  AtCarrier
  OutForDelivery
  Delivered
  Returned
  Cancelled
}

pub type Event {
  Expected(order: Id, email: String, address: String, items: Int, at: Instant)
  BookingStarted(order: Id, address: String, items: Int)
  CalledOff(order: Id)
  LabelIssued(order: Id, tracking: String, late_at: Instant)
  BookingFailed(order: Id, reason: String)
  AddressChanged(order: Id, address: String)
  /// A tracking number may be on more than one parcel.
  LeftForDelivery(tracking: String)
  ArrivedAtCustomer(tracking: String, orders: Bag(Id))
  CameBack(tracking: String, orders: Bag(Id))
  ParcelLate(order: Id, email: String, address: String)
}

pub type Refusal {
  UnknownShipment
  AlreadyBooked
  NotStuck
}

pub fn service() -> Service {
  tazuna.service(
    "shipping",
    start: Data(shipments: table.new()),
    apply: apply,
    inputs: [
      change_address(),
      rebook(),
      hear_placed(),
      hear_payment(),
      hear_cancelled(),
      hear_booking(),
      hear_scan(),
      parcel_is_late(),
      tracking(),
    ],
    outputs: [tell_deliveries(), book_parcel(), mail_customer()],
    always: [
      every_parcel_has_an_address(),
      every_parcel_holds_an_item(),
      a_booked_parcel_has_a_tracking_number(),
      a_parcel_on_its_way_has_a_tracking_number(),
      a_late_parcel_is_reported(),
      a_parcel_is_late_only_once_booked(),
      each_label_travels_ended_or_is_late(),
    ],
    deadlines: [],
    own_deadlines: [a_booked_parcel_arrives_returns_or_is_late_within_5_days()],
  )
}

fn apply(data: Data, event: Event) -> Data {
  case event {
    Expected(order:, email:, address:, items:, at:) -> {
      let new =
        Shipment(
          email:,
          address:,
          items:,
          state: Pending,
          tracking: None,
          late_at: at,
          reported_late: False,
        )
      Data(shipments: table.insert(data.shipments, order, new))
    }
    BookingStarted(order:, ..) -> set_state(data, order, Booking)
    CalledOff(order:) -> set_state(data, order, Cancelled)
    LabelIssued(order:, tracking:, late_at:) ->
      update(data, order, fn(s) {
        Shipment(..s, state: AtCarrier, tracking: Some(tracking), late_at:)
      })
    BookingFailed(order:, ..) -> set_state(data, order, Stuck)
    AddressChanged(order:, address:) ->
      update(data, order, fn(s) { Shipment(..s, address:) })
    LeftForDelivery(tracking:) ->
      scanned(data, tracking, fn(state) { state == AtCarrier }, OutForDelivery)
    ArrivedAtCustomer(tracking:, ..) ->
      scanned(data, tracking, is_travelling, Delivered)
    CameBack(tracking:, ..) -> scanned(data, tracking, is_travelling, Returned)
    ParcelLate(order:, ..) ->
      update(data, order, fn(s) { Shipment(..s, reported_late: True) })
  }
}

fn update(data: Data, id: Id, with: fn(Shipment) -> Shipment) -> Data {
  case table.get(data.shipments, id) {
    Ok(s) -> Data(shipments: table.insert(data.shipments, id, with(s)))
    Error(Nil) -> data
  }
}

fn set_state(data: Data, id: Id, state: ShipState) -> Data {
  update(data, id, fn(s) { Shipment(..s, state:) })
}

/// Moves every parcel with the tracking number from one state to another.
fn scanned(
  data: Data,
  tracking: String,
  from: fn(ShipState) -> Bool,
  to: ShipState,
) -> Data {
  Data(
    shipments: table.map_values(data.shipments, with: fn(_order, s) {
      case s.tracking == Some(tracking) && from(s.state) {
        True -> Shipment(..s, state: to)
        False -> s
      }
    }),
  )
}

fn is_travelling(state: ShipState) -> Bool {
  state == AtCarrier || state == OutForDelivery
}

fn is_not_yet_booked(state: ShipState) -> Bool {
  state == Pending || state == Booking || state == Stuck
}

// Inputs

pub type AddressChange {
  AddressChange(order: Id, address: String)
}

fn change_address() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Customer || ask.who == Staff },
    requires: [address_is_given()],
    events: fn(data: Data, ask: Ask(Caller, AddressChange), _step) {
      let AddressChange(order:, address:) = ask.what
      use s <- table.lookup(data.shipments, order, or: UnknownShipment)
      use <- refuse(
        unless: s.state == Pending || s.state == Stuck,
        with: AlreadyBooked,
      )
      Ok([AddressChanged(order:, address:)])
    },
    ensures: [the_parcel_goes_to_the_new_address()],
  )
}

fn address_is_given() -> Rule(fn(AddressChange) -> Bool) {
  tazuna.rule(fn(new: AddressChange) { new.address != "" })
}

fn the_parcel_goes_to_the_new_address() -> Rule(
  fn(Change(Data), Ask(Caller, AddressChange), Step) -> Bool,
) {
  tazuna.rule(fn(data: Change(Data), ask: Ask(Caller, AddressChange), _step) {
    case table.get(data.after.shipments, ask.what.order) {
      Ok(s) -> s.address == ask.what.address
      Error(Nil) -> False
    }
  })
}

/// Staff book a stuck parcel again, usually after fixing its address.
fn rebook() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), _step) {
      use s <- table.lookup(data.shipments, ask.what, or: UnknownShipment)
      use <- refuse(unless: s.state == Stuck, with: NotStuck)
      Ok([BookingStarted(ask.what, s.address, s.items)])
    },
    ensures: [the_parcel_is_booked_again()],
  )
}

fn the_parcel_is_booked_again() -> Rule(
  fn(Change(Data), Ask(Caller, Id), Step) -> Bool,
) {
  tazuna.rule(fn(data: Change(Data), ask: Ask(Caller, Id), _step) {
    case table.get(data.after.shipments, ask.what) {
      Ok(s) -> s.state == Booking
      Error(Nil) -> False
    }
  })
}

fn hear_placed() -> Input(Data, Event) {
  tazuna.on_message(
    from: orders.placed(),
    late_by: NoLimit,
    events: fn(data: Data, placed: OrderPlaced, step: Step) {
      case table.get(data.shipments, placed.order) {
        Ok(_) -> []
        Error(Nil) -> [
          Expected(
            order: placed.order,
            email: placed.email,
            address: placed.address,
            items: bag.sum(placed.lines, of: fn(line) { line.quantity }),
            at: step.now,
          ),
        ]
      }
    },
  )
}

fn hear_payment() -> Input(Data, Event) {
  tazuna.on_message(
    from: payments.outcomes(),
    late_by: NoLimit,
    events: fn(data: Data, news: PaymentOutcome, _step) {
      case news {
        ChargeCaptured(order:, ..) ->
          case table.get(data.shipments, order) {
            Ok(Shipment(state: Pending, address:, items:, ..)) -> [
              BookingStarted(order:, address:, items:),
            ]
            _ -> []
          }
        _ -> []
      }
    },
  )
}

fn hear_cancelled() -> Input(Data, Event) {
  tazuna.on_message(
    from: orders.cancelled(),
    late_by: NoLimit,
    events: fn(data: Data, cancelled: OrderCancelled, _step) {
      case table.get(data.shipments, cancelled.order) {
        Ok(s) ->
          case is_not_yet_booked(s.state) {
            True -> [CalledOff(order: cancelled.order)]
            False -> []
          }
        Error(Nil) -> []
      }
    },
  )
}

fn hear_booking() -> Input(Data, Event) {
  tazuna.on_message(
    from: carrier.booking_replies(),
    late_by: NoLimit,
    events: fn(data: Data, reply: BookingReply, step: Step) {
      let order = reply.asked.order
      case table.get(data.shipments, order), reply {
        Ok(Shipment(state: Booking, ..)), Booked(tracking:, ..) -> {
          let late_at = instant.add(step.now, duration.days(5))
          [LabelIssued(order:, tracking:, late_at:)]
        }
        Ok(Shipment(state: Booking, ..)), NotBooked(why: Unserviceable, ..) -> [
          BookingFailed(order:, reason: "address not served"),
        ]
        Ok(Shipment(state: Booking, ..)), NotBooked(why: CarrierBusy, ..) -> [
          BookingFailed(order:, reason: "carrier busy"),
        ]
        _, _ -> []
      }
    },
  )
}

fn hear_scan() -> Input(Data, Event) {
  tazuna.on_message(
    from: carrier.scans(),
    late_by: NoLimit,
    events: fn(data: Data, scan: Scan, _step) {
      let orders =
        table.keys(
          table.filter(data.shipments, keeping: fn(_order, s) {
            s.tracking == Some(scan.tracking) && is_travelling(s.state)
          }),
        )
      case scan {
        carrier.OutForDelivery(tracking:) -> [LeftForDelivery(tracking:)]
        carrier.DeliveredTo(tracking:) -> [
          ArrivedAtCustomer(tracking:, orders:),
        ]
        carrier.ReturnedToSender(tracking:) -> [CameBack(tracking:, orders:)]
      }
    },
  )
}

fn parcel_is_late() -> Input(Data, Event) {
  tazuna.on_timer(
    rows: fn(data: Data) { data.shipments },
    due: fn(s: Shipment) -> Option(Instant) {
      case is_travelling(s.state) && !s.reported_late {
        True -> Some(s.late_at)
        False -> None
      }
    },
    late_by: AtMost(duration.milliseconds(0)),
    events: fn(_data, row: Row(Id, Shipment), _step) {
      [ParcelLate(row.key, row.value.email, row.value.address)]
    },
  )
}

fn tracking() -> Input(Data, Event) {
  tazuna.on_query(
    allows: fn(ask) { ask.who == Customer || ask.who == Staff },
    requires: [],
    result: fn(data: Data, ask: Ask(Caller, Id), _now) -> Option(String) {
      case table.get(data.shipments, ask.what) {
        Ok(s) -> s.tracking
        Error(Nil) -> None
      }
    },
  )
}

// Outputs

fn tell_deliveries() -> Output(Data, Event) {
  tazuna.send(
    to: shipping.deliveries(),
    messages: fn(event) {
      case event {
        ArrivedAtCustomer(orders:, ..) -> bag.map(orders, with: ParcelDelivered)
        CameBack(orders:, ..) -> bag.map(orders, with: ParcelReturned)
        _ -> bag.from_list([])
      }
    },
    promises: [],
  )
}

fn book_parcel() -> Output(Data, Event) {
  tazuna.send(
    to: carrier.bookings(),
    messages: fn(event) {
      bag.from_list(case event {
        BookingStarted(order:, address:, items:) -> [
          Parcel(order:, address:, items:),
        ]
        _ -> []
      })
    },
    promises: [],
  )
}

fn mail_customer() -> Output(Data, Event) {
  tazuna.send(
    to: mailer.parcel_mails(),
    messages: fn(event) {
      bag.from_list(case event {
        ParcelLate(email:, address:, ..) -> [
          Mail(
            to: email,
            subject: "Your parcel is late",
            body: "We are sorry: your parcel to "
              <> address
              <> " is taking longer than planned.",
          ),
        ]
        _ -> []
      })
    },
    promises: [],
  )
}

// Always

fn every_parcel_has_an_address() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.shipments, satisfying: fn(_order, s) { s.address != "" })
  })
}

fn every_parcel_holds_an_item() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.shipments, satisfying: fn(_order, s) { s.items >= 1 })
  })
}

fn a_booked_parcel_has_a_tracking_number() -> Rule(
  fn(Data, OwnPast(Event)) -> Bool,
) {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.shipments, satisfying: fn(_order, s) {
      case s.state {
        AtCarrier | OutForDelivery | Delivered | Returned -> s.tracking != None
        _ -> True
      }
    })
  })
}

fn a_parcel_on_its_way_has_a_tracking_number() -> Rule(
  fn(Data, OwnPast(Event)) -> Bool,
) {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.shipments, satisfying: fn(_order, s) {
      !is_travelling(s.state) || s.tracking != None
    })
  })
}

fn a_parcel_is_late_only_once_booked() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.shipments, satisfying: fn(_order, s) {
      !s.reported_late || !is_not_yet_booked(s.state)
    })
  })
}

fn a_late_parcel_is_reported() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    bag.all(own.events, satisfying: fn(event) {
      case event.message {
        ParcelLate(order:, ..) ->
          case table.get(data.shipments, order) {
            Ok(s) -> s.reported_late
            Error(Nil) -> False
          }
        _ -> True
      }
    })
  })
}

fn each_label_travels_ended_or_is_late() -> Rule(
  fn(Data, OwnPast(Event)) -> Bool,
) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    bag.all(own.events, satisfying: fn(event) {
      case event.message {
        LabelIssued(order:, tracking:, late_at:) ->
          late_at == instant.add(event.at, duration.days(5))
          && {
            has_ended_or_is_late(own, order)
            || case table.get(data.shipments, order) {
              Ok(s) ->
                is_travelling(s.state)
                && s.tracking == Some(tracking)
                && s.late_at == late_at
                && !s.reported_late
              Error(Nil) -> False
            }
          }
        _ -> True
      }
    })
  })
}

fn has_ended_or_is_late(own: OwnPast(Event), id: Id) -> Bool {
  bag.any(own.events, satisfying: fn(event) {
    case event.message {
      ArrivedAtCustomer(orders:, ..) | CameBack(orders:, ..) ->
        bag.contains(orders, id)
      ParcelLate(order:, ..) -> order == id
      _ -> False
    }
  })
}

// Deadlines

fn a_booked_parcel_arrives_returns_or_is_late_within_5_days() -> Deadline(
  OwnPast(Event),
) {
  tazuna.deadline(
    after: tazuna.own_events(),
    by: fn(event, at) {
      case event {
        LabelIssued(..) -> Some(instant.add(at, duration.days(5)))
        _ -> None
      }
    },
    done: fn(event, own) {
      case event {
        LabelIssued(order:, ..) -> has_ended_or_is_late(own, order)
        _ -> True
      }
    },
  )
}

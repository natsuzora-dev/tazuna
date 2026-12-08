//// Shipping: once an order is paid, shipping books a parcel with the
//// carrier and follows the carrier's scans. A parcel not delivered five
//// days after booking is reported late, and the customer hears about it.

import gleam/option.{type Option, None, Some}
import shop/carrier.{type Scan}
import shop/mailer
import shop/orders/state as orders_state
import shop/payments
import shop/shared.{
  type Caller, type Line, type OrderCancelled, type OrderPlaced,
  type PaymentOutcome, Customer, Staff,
}
import tazuna.{
  type ApplyContext, type CommandContext, type Id, type QueryContext,
  type ReactionContext, type Source, type TimerContext,
}
import tazuna/bag
import tazuna/duration
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

pub type ShipState {
  Pending
  Booking
  Stuck
  Booked
  OutForDelivery
  Delivered
  Returned
  Cancelled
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

pub type Records {
  Records(shipments: Table(Id, Shipment))
}

pub fn delivery_events() -> Source(Records, shared.Delivery) {
  tazuna.source(name: "delivery")
}

pub type Event {
  Expected(placed: OrderPlaced)
  PaymentNews(outcome: PaymentOutcome)
  CalledOff(cancelled: OrderCancelled)
  Scanned(scan: Scan)
  LabelIssued(order: Id, tracking: String)
  BookingFailed(order: Id, reason: String)
  AddressChanged(order: Id, address: String)
  Rebooked(order: Id)
  ParcelLate(order: Id)
}

pub type Rejection {
  UnknownShipment
  AlreadyBooked
  NotStuck
  NotInTransit
}

pub type AddressChange {
  AddressChange(order: Id, address: String)
}

pub type Booking {
  Requesting
}

pub type Transit {
  InTransit
  Late
}

pub fn service() -> tazuna.Service(Records) {
  tazuna.service(
    name: "shipping",
    initial: Records(shipments: table.new()),
    apply: apply,
    declarations: [
      tazuna.declare_command(change_address()),
      tazuna.declare_command(rebook()),
      tazuna.declare_command(report_late()),
      tazuna.declare_query(tracking()),
      tazuna.declare_source(delivery_events()),
    ],
    subscriptions: [
      tazuna.subscribe(to: orders_state.order_placed_events(), wrap: Expected),
      tazuna.subscribe(to: payments.payment_outcome_events(), wrap: PaymentNews),
      tazuna.subscribe(
        to: orders_state.order_cancelled_events(),
        wrap: CalledOff,
      ),
      tazuna.subscribe(to: carrier.scan_events(), wrap: Scanned),
    ],
    machines: [
      tazuna.any_machine(booking()),
      tazuna.any_machine(delivery_watch()),
    ],
    reactions: [apologise()],
    invariants: invariants(),
    responses: [a_booked_parcel_arrives_returns_or_is_late_within_5_days()],
    cascade: 2,
    scenarios: [],
  )
}

fn apply(ctx: ApplyContext(Records), event: Event) -> Records {
  let records = ctx.records
  case event {
    Expected(placed) ->
      case table.get(records.shipments, placed.order) {
        Ok(_) -> records
        Error(Nil) ->
          Records(shipments: table.insert(
            records.shipments,
            placed.order,
            Shipment(
              email: placed.email,
              address: placed.address,
              items: bag.sum(placed.lines, of: quantity),
              state: Pending,
              tracking: None,
              late_at: ctx.now,
              reported_late: False,
            ),
          ))
      }
    PaymentNews(shared.Captured(order, _amount)) ->
      change(records, order, fn(state) { state == Pending }, into(Booking))
    PaymentNews(_) -> records
    CalledOff(cancelled) ->
      change(records, cancelled.order, not_yet_booked, into(Cancelled))
    Scanned(carrier.OutForDelivery(tracking)) ->
      scanned(records, tracking, fn(state) { state == Booked }, OutForDelivery)
    Scanned(carrier.DeliveredTo(tracking)) ->
      scanned(records, tracking, travelling, Delivered)
    Scanned(carrier.ReturnedToSender(tracking)) ->
      scanned(records, tracking, travelling, Returned)
    LabelIssued(order, tracking) ->
      change(records, order, fn(state) { state == Booking }, fn(shipment) {
        Shipment(
          ..shipment,
          state: Booked,
          tracking: Some(tracking),
          late_at: instant.add(ctx.now, duration.hours(5 * 24)),
        )
      })
    BookingFailed(order, _reason) ->
      change(records, order, fn(state) { state == Booking }, into(Stuck))
    AddressChanged(order, address) ->
      change(records, order, not_yet_booked, fn(shipment) {
        Shipment(..shipment, address: address)
      })
    Rebooked(order) ->
      change(records, order, fn(state) { state == Stuck }, into(Booking))
    ParcelLate(order) ->
      change(records, order, travelling, fn(shipment) {
        Shipment(..shipment, reported_late: True)
      })
  }
}

fn quantity(line: Line) -> Int {
  line.quantity
}

fn change(
  records: Records,
  order: Id,
  when: fn(ShipState) -> Bool,
  to: fn(Shipment) -> Shipment,
) -> Records {
  case table.get(records.shipments, order) {
    Ok(shipment) ->
      case when(shipment.state) {
        True ->
          Records(shipments: table.insert(
            records.shipments,
            order,
            to(shipment),
          ))
        False -> records
      }
    Error(Nil) -> records
  }
}

fn into(state: ShipState) -> fn(Shipment) -> Shipment {
  fn(shipment) { Shipment(..shipment, state: state) }
}

fn not_yet_booked(state: ShipState) -> Bool {
  state == Pending || state == Booking || state == Stuck
}

/// Moves every parcel with the tracking number from one state to another.
fn scanned(
  records: Records,
  tracking: String,
  from: fn(ShipState) -> Bool,
  to: ShipState,
) -> Records {
  Records(
    shipments: table.map_values(records.shipments, with: fn(_order, shipment) {
      case shipment.tracking == Some(tracking) && from(shipment.state) {
        True -> Shipment(..shipment, state: to)
        False -> shipment
      }
    }),
  )
}

fn travelling(state: ShipState) -> Bool {
  state == Booked || state == OutForDelivery
}

pub fn change_address() -> tazuna.Command(
  Records,
  Event,
  Caller,
  AddressChange,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "change address",
    callers: tazuna.outside(Customer, [Staff]),
    accepts: [
      tazuna.rule("address is given", fn(input: AddressChange) {
        input.address != ""
      }),
    ],
    decide: fn(ctx: CommandContext(Records, Caller, AddressChange)) {
      use shipment <- table.lookup(
        ctx.records.shipments,
        ctx.input.order,
        or: UnknownShipment,
      )
      use <- tazuna.require(
        shipment.state == Pending || shipment.state == Stuck,
        or: AlreadyBooked,
      )
      Ok([AddressChanged(ctx.input.order, ctx.input.address)])
    },
    ensures: [
      tazuna.rule(
        "the parcel goes to the new address",
        fn(after: tazuna.After(Records, Caller, AddressChange)) {
          case table.get(after.records.shipments, after.ctx.input.order) {
            Ok(shipment) -> shipment.address == after.ctx.input.address
            Error(Nil) -> False
          }
        },
      ),
    ],
  )
}

/// Staff book a stuck parcel again, usually after fixing its address.
pub fn rebook() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Id,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "rebook",
    callers: tazuna.outside(Staff, []),
    accepts: [],
    decide: fn(ctx: CommandContext(Records, Caller, Id)) {
      use shipment <- table.lookup(
        ctx.records.shipments,
        ctx.input,
        or: UnknownShipment,
      )
      use <- tazuna.require(shipment.state == Stuck, or: NotStuck)
      Ok([Rebooked(ctx.input)])
    },
    ensures: [
      tazuna.rule(
        "the parcel is booked again",
        fn(after: tazuna.After(Records, Caller, Id)) {
          state_of(after.records, after.ctx.input) == Some(Booking)
        },
      ),
    ],
  )
}

fn state_of(records: Records, order: Id) -> Option(ShipState) {
  case table.get(records.shipments, order) {
    Ok(shipment) -> Some(shipment.state)
    Error(Nil) -> None
  }
}

pub fn report_late() -> tazuna.Command(
  Records,
  Event,
  Caller,
  Id,
  Rejection,
  tazuna.Sendable,
) {
  tazuna.command(
    name: "report late",
    callers: tazuna.own(),
    accepts: [],
    decide: fn(ctx: CommandContext(Records, Caller, Id)) {
      use shipment <- table.lookup(
        ctx.records.shipments,
        ctx.input,
        or: UnknownShipment,
      )
      use <- tazuna.require(travelling(shipment.state), or: NotInTransit)
      Ok([ParcelLate(ctx.input)])
    },
    ensures: [],
  )
}

pub fn tracking() -> tazuna.Query(
  Records,
  Caller,
  Id,
  Option(String),
  tazuna.OutsideOnly,
) {
  tazuna.query(
    name: "tracking",
    callers: tazuna.outside(Customer, [Staff]),
    accepts: [],
    resolve: fn(ctx: QueryContext(Records, Caller, Id)) {
      case table.get(ctx.records.shipments, ctx.input) {
        Ok(shipment) -> shipment.tracking
        Error(Nil) -> None
      }
    },
  )
}

/// One instance per parcel being booked: it asks the carrier for a label.
fn booking() -> tazuna.Machine(Records, Event, Id, Booking) {
  tazuna.machine(
    name: "booking",
    instances: fn(records: Records) {
      table.keys(
        table.filter(records.shipments, keeping: fn(_order, shipment) {
          shipment.state == Booking
        }),
      )
    },
    initial: Requesting,
    on: fn(_ctx, _event) { tazuna.Stay },
    timers: tazuna.no_timers(),
    effect: fn(ctx) {
      let order = ctx.key
      case table.get(ctx.records.shipments, order) {
        Ok(shipment) -> [
          tazuna.request_command(
            command: carrier.book(),
            input: carrier.Parcel(
              order: order,
              address: shipment.address,
              items: shipment.items,
            ),
            on_answer: fn(answer) {
              case answer {
                Ok(label) -> [LabelIssued(order, label.tracking)]
                Error(carrier.Unserviceable) -> [
                  BookingFailed(order, "address not served"),
                ]
                Error(carrier.CarrierBusy) -> [
                  BookingFailed(order, "carrier busy"),
                ]
              }
            },
          ),
        ]
        Error(Nil) -> []
      }
    },
    invariants: [],
  )
}

/// One instance per parcel on its way: at its late-at time, five days after
/// booking, it is late.
fn delivery_watch() -> tazuna.Machine(Records, Event, Id, Transit) {
  tazuna.machine(
    name: "delivery watch",
    instances: fn(records: Records) {
      table.keys(
        table.filter(records.shipments, keeping: fn(_order, shipment) {
          travelling(shipment.state)
        }),
      )
    },
    initial: InTransit,
    on: fn(_ctx, _event) { tazuna.Stay },
    timers: tazuna.timers(
      due: fn(ctx: TimerContext(Records, Id, Transit)) {
        case ctx.state, table.get(ctx.records.shipments, ctx.key) {
          InTransit, Ok(shipment) ->
            Some(tazuna.Timer(at: shipment.late_at, enter: Late))
          _, _ -> None
        }
      },
      firing: tazuna.late_by_at_most(duration.milliseconds(0)),
    ),
    effect: fn(ctx) {
      case ctx.state {
        InTransit -> []
        Late -> [
          tazuna.send_command(
            command: report_late(),
            input: ctx.key,
            on_answer: fn(_answer) { [] },
          ),
        ]
      }
    },
    invariants: [
      tazuna.rule(
        "a parcel on its way has a tracking number",
        fn(ctx: tazuna.MachineContext(Records, Id, Transit)) {
          case table.get(ctx.records.shipments, ctx.key) {
            Ok(shipment) -> shipment.tracking != None
            Error(Nil) -> False
          }
        },
      ),
      tazuna.rule(
        "a late parcel is reported",
        fn(ctx: tazuna.MachineContext(Records, Id, Transit)) {
          case ctx.state, table.get(ctx.records.shipments, ctx.key) {
            Late, Ok(shipment) -> shipment.reported_late
            _, _ -> True
          }
        },
      ),
    ],
  )
}

/// Tells the customer their parcel is late.
fn apologise() -> tazuna.Reaction(Records, Event) {
  tazuna.reaction(
    name: "apologise",
    react: fn(ctx: ReactionContext(Records), event) {
      case event {
        ParcelLate(order) ->
          case table.get(ctx.records.shipments, order) {
            Ok(shipment) -> [
              tazuna.request_command(
                command: mailer.send(),
                input: mailer.Mail(
                  to: shipment.email,
                  subject: "Your parcel is late",
                  body: "We are sorry: your parcel to "
                    <> shipment.address
                    <> " is taking longer than planned.",
                ),
                on_answer: fn(_answer) { [] },
              ),
            ]
            Error(Nil) -> []
          }
        _ -> []
      }
    },
  )
}

fn invariants() -> List(tazuna.Rule(Records)) {
  [
    tazuna.rule("every parcel has an address", fn(records: Records) {
      table.all(records.shipments, satisfying: fn(_order, shipment) {
        shipment.address != ""
      })
    }),
    tazuna.rule("every parcel holds an item", fn(records: Records) {
      table.all(records.shipments, satisfying: fn(_order, shipment) {
        shipment.items >= 1
      })
    }),
    tazuna.rule("a booked parcel has a tracking number", fn(records: Records) {
      table.all(records.shipments, satisfying: fn(_order, shipment) {
        case shipment.state {
          Booked | OutForDelivery | Delivered | Returned ->
            shipment.tracking != None
          _ -> True
        }
      })
    }),
  ]
}

fn a_booked_parcel_arrives_returns_or_is_late_within_5_days() -> tazuna.Response(
  Records,
  Event,
) {
  tazuna.response(
    name: "a booked parcel arrives, returns or is late within 5 days",
    after: fn(event) {
      case event {
        LabelIssued(..) -> True
        _ -> False
      }
    },
    then: fn(trigger, event) {
      case trigger, event {
        LabelIssued(tracking:, ..), Scanned(carrier.DeliveredTo(scanned)) ->
          scanned == tracking
        LabelIssued(tracking:, ..), Scanned(carrier.ReturnedToSender(scanned))
        -> scanned == tracking
        LabelIssued(order:, ..), ParcelLate(late) -> late == order
        _, _ -> False
      }
    },
    within: duration.hours(5 * 24),
    deadline: fn(records: Records, trigger) {
      case trigger {
        LabelIssued(order:, tracking:) ->
          case table.get(records.shipments, order) {
            Ok(shipment) ->
              case
                travelling(shipment.state)
                && shipment.tracking == Some(tracking)
                && !shipment.reported_late
              {
                True -> Some(shipment.late_at)
                False -> None
              }
            Error(Nil) -> None
          }
        _ -> None
      }
    },
  )
}

/// How far prove, explore and search look in this service.
pub fn scope() -> tazuna.Scope {
  tazuna.scope(
    service: service(),
    bounds: tazuna.bounds(at_most: 2, except: [
      tazuna.bound(
        of: tazuna.table_field(fn(records: Records) { records.shipments }),
        at_most: 3,
      ),
    ]),
    explore: tazuna.explore(
      depth: 6,
      states: 800,
      items_at_most: 2,
      waits: [],
      values: [
        // Every parcel holds an item and has an address: 0 and 1 units, "" and an
        // address. Scans try the label's tracking number and another.
        tazuna.values(
          of: tazuna.source_input(orders_state.order_placed_events()),
          try: [
            tazuna.ints([0, 1]),
            tazuna.strings(["", "1 Chome"]),
            tazuna.outside_ids(1),
          ],
        ),
        tazuna.values(
          of: tazuna.source_input(payments.payment_outcome_events()),
          try: [
            tazuna.ints([1]),
            tazuna.strings(["declined"]),
            tazuna.outside_ids(1),
          ],
        ),
        tazuna.values(
          of: tazuna.source_input(orders_state.order_cancelled_events()),
          try: [
            tazuna.strings(["cancelled by customer"]),
            tazuna.outside_ids(1),
          ],
        ),
        tazuna.values(of: tazuna.source_input(carrier.scan_events()), try: [
          tazuna.strings(["TRK-1", "TRK-2"]),
        ]),
        tazuna.values(of: tazuna.external_command_input(carrier.book()), try: [
          tazuna.strings(["TRK-1"]),
        ]),
        tazuna.values(of: tazuna.command_input(change_address()), try: [
          tazuna.strings(["2 Chome"]),
          tazuna.outside_ids(1),
        ]),
        tazuna.values(of: tazuna.command_input(rebook()), try: [
          tazuna.outside_ids(1),
        ]),
        tazuna.values(of: tazuna.query_input(tracking()), try: [
          tazuna.outside_ids(1),
        ]),
      ],
    ),
    search: tazuna.search(steps: 4),
  )
}

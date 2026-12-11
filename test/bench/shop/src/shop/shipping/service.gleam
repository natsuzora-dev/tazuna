//// Shipping: once an order is paid, shipping books a parcel with the
//// carrier and follows the carrier's scans. A parcel not delivered five
//// days after booking is reported late, and the customer hears about it.

import gleam/option
import shop/carrier
import shop/mailer
import shop/orders
import shop/payments
import shop/shared
import shop/shipping
import tazuna
import tazuna/bag
import tazuna/duration
import tazuna/instant
import tazuna/table

pub type Event {
  Expected(placed: orders.OrderPlaced)
  PaymentNews(outcome: payments.PaymentOutcome)
  CalledOff(cancelled: orders.OrderCancelled)
  Scanned(scan: carrier.Scan)
  LabelIssued(order: tazuna.Id, tracking: String)
  BookingFailed(order: tazuna.Id, reason: String)
  AddressChanged(order: tazuna.Id, address: String)
  Rebooked(order: tazuna.Id)
  ParcelLate(order: tazuna.Id)
}

pub type Rejection {
  UnknownShipment
  AlreadyBooked
  NotStuck
  NotInTransit
}

pub type AddressChange {
  AddressChange(order: tazuna.Id, address: String)
}

pub type Booking {
  Requesting
}

pub type Transit {
  InTransit
  Late
}

pub fn service() -> tazuna.Service(shipping.Records) {
  tazuna.service(
    name: "shipping",
    initial: shipping.Records(shipments: table.new()),
    apply: apply,
    declarations: [
      tazuna.declare_command(change_address()),
      tazuna.declare_command(rebook()),
      tazuna.declare_command(report_late()),
      tazuna.declare_query(tracking()),
      tazuna.declare_source(shipping.delivery_events()),
    ],
    subscriptions: [
      tazuna.subscribe(to: orders.order_placed_events(), wrap: Expected),
      tazuna.subscribe(to: payments.payment_outcome_events(), wrap: PaymentNews),
      tazuna.subscribe(to: orders.order_cancelled_events(), wrap: CalledOff),
      tazuna.subscribe(to: carrier.scan_events(), wrap: Scanned),
    ],
    machines: [
      tazuna.any_machine(booking()),
      tazuna.any_machine(delivery_watch()),
    ],
    reactions: [apologise()],
    invariants: invariants(),
    deadlines: [a_booked_parcel_arrives_returns_or_is_late_within_5_days()],
    cascade: 2,
  )
}

fn apply(
  ctx: tazuna.ApplyContext(shipping.Records),
  event: Event,
) -> shipping.Records {
  let records = ctx.records
  case event {
    Expected(placed) ->
      case table.get(records.shipments, placed.order) {
        Ok(_) -> records
        Error(Nil) ->
          shipping.Records(shipments: table.insert(
            records.shipments,
            placed.order,
            shipping.Shipment(
              email: placed.email,
              address: placed.address,
              items: bag.sum(placed.lines, of: quantity),
              state: shipping.Pending,
              tracking: option.None,
              late_at: ctx.now,
              reported_late: False,
            ),
          ))
      }
    PaymentNews(payments.ChargeCaptured(order, _amount)) ->
      change(
        records,
        order,
        fn(state) { state == shipping.Pending },
        into(shipping.Booking),
      )
    PaymentNews(_) -> records
    CalledOff(cancelled) ->
      change(records, cancelled.order, not_yet_booked, into(shipping.Cancelled))
    Scanned(carrier.OutForDelivery(tracking)) ->
      scanned(
        records,
        tracking,
        fn(state) { state == shipping.Booked },
        shipping.OutForDelivery,
      )
    Scanned(carrier.DeliveredTo(tracking)) ->
      scanned(records, tracking, travelling, shipping.Delivered)
    Scanned(carrier.ReturnedToSender(tracking)) ->
      scanned(records, tracking, travelling, shipping.Returned)
    LabelIssued(order, tracking) ->
      change(
        records,
        order,
        fn(state) { state == shipping.Booking },
        fn(shipment) {
          shipping.Shipment(
            ..shipment,
            state: shipping.Booked,
            tracking: option.Some(tracking),
            late_at: instant.add(ctx.now, duration.hours(5 * 24)),
          )
        },
      )
    BookingFailed(order, _reason) ->
      change(
        records,
        order,
        fn(state) { state == shipping.Booking },
        into(shipping.Stuck),
      )
    AddressChanged(order, address) ->
      change(records, order, not_yet_booked, fn(shipment) {
        shipping.Shipment(..shipment, address: address)
      })
    Rebooked(order) ->
      change(
        records,
        order,
        fn(state) { state == shipping.Stuck },
        into(shipping.Booking),
      )
    ParcelLate(order) ->
      change(records, order, travelling, fn(shipment) {
        shipping.Shipment(..shipment, reported_late: True)
      })
  }
}

fn quantity(line: shared.Line) -> Int {
  line.quantity
}

fn change(
  records: shipping.Records,
  order: tazuna.Id,
  when: fn(shipping.ShipState) -> Bool,
  to: fn(shipping.Shipment) -> shipping.Shipment,
) -> shipping.Records {
  case table.get(records.shipments, order) {
    Ok(shipment) ->
      case when(shipment.state) {
        True ->
          shipping.Records(shipments: table.insert(
            records.shipments,
            order,
            to(shipment),
          ))
        False -> records
      }
    Error(Nil) -> records
  }
}

fn into(
  state: shipping.ShipState,
) -> fn(shipping.Shipment) -> shipping.Shipment {
  fn(shipment) { shipping.Shipment(..shipment, state: state) }
}

fn not_yet_booked(state: shipping.ShipState) -> Bool {
  state == shipping.Pending
  || state == shipping.Booking
  || state == shipping.Stuck
}

/// Moves every parcel with the tracking number from one state to another.
fn scanned(
  records: shipping.Records,
  tracking: String,
  from: fn(shipping.ShipState) -> Bool,
  to: shipping.ShipState,
) -> shipping.Records {
  shipping.Records(
    shipments: table.map_values(records.shipments, with: fn(_order, shipment) {
      case shipment.tracking == option.Some(tracking) && from(shipment.state) {
        True -> shipping.Shipment(..shipment, state: to)
        False -> shipment
      }
    }),
  )
}

fn travelling(state: shipping.ShipState) -> Bool {
  state == shipping.Booked || state == shipping.OutForDelivery
}

pub fn change_address() -> tazuna.Command(
  shipping.Records,
  Event,
  shared.Caller,
  AddressChange,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "change address",
    callers: tazuna.outside(shared.Customer, [shared.Staff]),
    accepts: [
      tazuna.rule("address is given", fn(input: AddressChange) {
        input.address != ""
      }),
    ],
    decide: fn(
      ctx: tazuna.CommandContext(shipping.Records, shared.Caller, AddressChange),
    ) {
      use shipment <- table.lookup(
        ctx.records.shipments,
        ctx.input.order,
        or: UnknownShipment,
      )
      use <- tazuna.require(
        shipment.state == shipping.Pending || shipment.state == shipping.Stuck,
        or: AlreadyBooked,
      )
      Ok([AddressChanged(ctx.input.order, ctx.input.address)])
    },
    ensures: [
      tazuna.rule(
        "the parcel goes to the new address",
        fn(after: tazuna.After(shipping.Records, shared.Caller, AddressChange)) {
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
  shipping.Records,
  Event,
  shared.Caller,
  tazuna.Id,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    name: "rebook",
    callers: tazuna.outside(shared.Staff, []),
    accepts: [],
    decide: fn(
      ctx: tazuna.CommandContext(shipping.Records, shared.Caller, tazuna.Id),
    ) {
      use shipment <- table.lookup(
        ctx.records.shipments,
        ctx.input,
        or: UnknownShipment,
      )
      use <- tazuna.require(shipment.state == shipping.Stuck, or: NotStuck)
      Ok([Rebooked(ctx.input)])
    },
    ensures: [
      tazuna.rule(
        "the parcel is booked again",
        fn(after: tazuna.After(shipping.Records, shared.Caller, tazuna.Id)) {
          state_of(after.records, after.ctx.input)
          == option.Some(shipping.Booking)
        },
      ),
    ],
  )
}

fn state_of(
  records: shipping.Records,
  order: tazuna.Id,
) -> option.Option(shipping.ShipState) {
  case table.get(records.shipments, order) {
    Ok(shipment) -> option.Some(shipment.state)
    Error(Nil) -> option.None
  }
}

pub fn report_late() -> tazuna.Command(
  shipping.Records,
  Event,
  shared.Caller,
  tazuna.Id,
  Rejection,
  tazuna.Sendable,
) {
  tazuna.command(
    name: "report late",
    callers: tazuna.own(),
    accepts: [],
    decide: fn(
      ctx: tazuna.CommandContext(shipping.Records, shared.Caller, tazuna.Id),
    ) {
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
  shipping.Records,
  shared.Caller,
  tazuna.Id,
  option.Option(String),
  tazuna.OutsideOnly,
) {
  tazuna.query(
    name: "tracking",
    callers: tazuna.outside(shared.Customer, [shared.Staff]),
    accepts: [],
    resolve: fn(
      ctx: tazuna.QueryContext(shipping.Records, shared.Caller, tazuna.Id),
    ) {
      case table.get(ctx.records.shipments, ctx.input) {
        Ok(shipment) -> shipment.tracking
        Error(Nil) -> option.None
      }
    },
  )
}

/// One instance per parcel being booked: it asks the carrier for a label.
fn booking() -> tazuna.Machine(shipping.Records, Event, tazuna.Id, Booking) {
  tazuna.machine(
    name: "booking",
    instances: fn(records: shipping.Records) {
      table.keys(
        table.filter(records.shipments, keeping: fn(_order, shipment) {
          shipment.state == shipping.Booking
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
fn delivery_watch() -> tazuna.Machine(
  shipping.Records,
  Event,
  tazuna.Id,
  Transit,
) {
  tazuna.machine(
    name: "delivery watch",
    instances: fn(records: shipping.Records) {
      table.keys(
        table.filter(records.shipments, keeping: fn(_order, shipment) {
          travelling(shipment.state)
        }),
      )
    },
    initial: InTransit,
    on: fn(_ctx, _event) { tazuna.Stay },
    timers: tazuna.timers(
      due: fn(ctx: tazuna.TimerContext(shipping.Records, tazuna.Id, Transit)) {
        case ctx.state, table.get(ctx.records.shipments, ctx.key) {
          InTransit, Ok(shipment) ->
            option.Some(tazuna.Timer(at: shipment.late_at, enter: Late))
          _, _ -> option.None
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
        fn(ctx: tazuna.MachineContext(shipping.Records, tazuna.Id, Transit)) {
          case table.get(ctx.records.shipments, ctx.key) {
            Ok(shipment) -> shipment.tracking != option.None
            Error(Nil) -> False
          }
        },
      ),
      tazuna.rule(
        "a late parcel is reported",
        fn(ctx: tazuna.MachineContext(shipping.Records, tazuna.Id, Transit)) {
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
fn apologise() -> tazuna.Reaction(shipping.Records, Event) {
  tazuna.reaction(
    name: "apologise",
    react: fn(ctx: tazuna.ReactionContext(shipping.Records), event) {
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

fn invariants() -> List(tazuna.Rule(shipping.Records)) {
  [
    tazuna.rule("every parcel has an address", fn(records: shipping.Records) {
      table.all(records.shipments, satisfying: fn(_order, shipment) {
        shipment.address != ""
      })
    }),
    tazuna.rule("every parcel holds an item", fn(records: shipping.Records) {
      table.all(records.shipments, satisfying: fn(_order, shipment) {
        shipment.items >= 1
      })
    }),
    tazuna.rule(
      "a booked parcel has a tracking number",
      fn(records: shipping.Records) {
        table.all(records.shipments, satisfying: fn(_order, shipment) {
          case shipment.state {
            shipping.Booked
            | shipping.OutForDelivery
            | shipping.Delivered
            | shipping.Returned -> shipment.tracking != option.None
            _ -> True
          }
        })
      },
    ),
  ]
}

fn a_booked_parcel_arrives_returns_or_is_late_within_5_days() -> tazuna.Deadline(
  shipping.Records,
  Event,
) {
  tazuna.deadline(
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
    at: fn(records: shipping.Records, trigger) {
      case trigger {
        LabelIssued(order:, tracking:) ->
          case table.get(records.shipments, order) {
            Ok(shipment) ->
              case
                travelling(shipment.state)
                && shipment.tracking == option.Some(tracking)
                && !shipment.reported_late
              {
                True -> option.Some(shipment.late_at)
                False -> option.None
              }
            Error(Nil) -> option.None
          }
        _ -> option.None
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
        of: tazuna.table_field(fn(records: shipping.Records) {
          records.shipments
        }),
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
          of: tazuna.source_input(orders.order_placed_events()),
          ints: [0, 1],
          strings: ["", "1 Chome"],
          dates: [],
          outside_ids: 1,
        ),
        tazuna.values(
          of: tazuna.source_input(payments.payment_outcome_events()),
          ints: [1],
          strings: ["declined"],
          dates: [],
          outside_ids: 1,
        ),
        tazuna.values(
          of: tazuna.source_input(orders.order_cancelled_events()),
          ints: [],
          strings: ["cancelled by customer"],
          dates: [],
          outside_ids: 1,
        ),
        tazuna.values(
          of: tazuna.source_input(carrier.scan_events()),
          ints: [],
          strings: ["TRK-1", "TRK-2"],
          dates: [],
          outside_ids: 0,
        ),
        tazuna.values(
          of: tazuna.external_command_input(carrier.book()),
          ints: [],
          strings: ["TRK-1"],
          dates: [],
          outside_ids: 0,
        ),
        tazuna.values(
          of: tazuna.command_input(change_address()),
          ints: [],
          strings: ["2 Chome"],
          dates: [],
          outside_ids: 1,
        ),
        tazuna.values(
          of: tazuna.command_input(rebook()),
          ints: [],
          strings: [],
          dates: [],
          outside_ids: 1,
        ),
        tazuna.values(
          of: tazuna.query_input(tracking()),
          ints: [],
          strings: [],
          dates: [],
          outside_ids: 1,
        ),
      ],
    ),
    search: tazuna.search(steps: 4),
  )
}

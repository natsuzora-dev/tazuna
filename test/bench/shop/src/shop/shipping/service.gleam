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

pub fn service() -> tazuna.Service(shipping.Data) {
  tazuna.service(
    name: "shipping",
    initial: shipping.Data(shipments: table.new()),
    apply: apply,
    declarations: [
      tazuna.declare_command(change_address()),
      tazuna.declare_command(rebook()),
      tazuna.declare_command(report_late()),
      tazuna.declare_query(tracking()),
      tazuna.declare_topic(shipping.delivery_events()),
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
    cascade_limit: 2,
  )
}

fn apply(
  ctx: tazuna.ApplyContext(shipping.Data),
  event: Event,
) -> shipping.Data {
  let data = ctx.data
  case event {
    Expected(placed) ->
      case table.get(data.shipments, placed.order) {
        Ok(_) -> data
        Error(Nil) ->
          shipping.Data(shipments: table.insert(
            data.shipments,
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
        data,
        order,
        fn(state) { state == shipping.Pending },
        into(shipping.Booking),
      )
    PaymentNews(_) -> data
    CalledOff(cancelled) ->
      change(data, cancelled.order, not_yet_booked, into(shipping.Cancelled))
    Scanned(carrier.OutForDelivery(tracking)) ->
      scanned(
        data,
        tracking,
        fn(state) { state == shipping.Booked },
        shipping.OutForDelivery,
      )
    Scanned(carrier.DeliveredTo(tracking)) ->
      scanned(data, tracking, travelling, shipping.Delivered)
    Scanned(carrier.ReturnedToSender(tracking)) ->
      scanned(data, tracking, travelling, shipping.Returned)
    LabelIssued(order, tracking) ->
      change(data, order, fn(state) { state == shipping.Booking }, fn(shipment) {
        shipping.Shipment(
          ..shipment,
          state: shipping.Booked,
          tracking: option.Some(tracking),
          late_at: instant.add(ctx.now, duration.hours(5 * 24)),
        )
      })
    BookingFailed(order, _reason) ->
      change(
        data,
        order,
        fn(state) { state == shipping.Booking },
        into(shipping.Stuck),
      )
    AddressChanged(order, address) ->
      change(data, order, not_yet_booked, fn(shipment) {
        shipping.Shipment(..shipment, address: address)
      })
    Rebooked(order) ->
      change(
        data,
        order,
        fn(state) { state == shipping.Stuck },
        into(shipping.Booking),
      )
    ParcelLate(order) ->
      change(data, order, travelling, fn(shipment) {
        shipping.Shipment(..shipment, reported_late: True)
      })
  }
}

fn quantity(line: shared.Line) -> Int {
  line.quantity
}

fn change(
  data: shipping.Data,
  order: tazuna.Id,
  when: fn(shipping.ShipState) -> Bool,
  to: fn(shipping.Shipment) -> shipping.Shipment,
) -> shipping.Data {
  case table.get(data.shipments, order) {
    Ok(shipment) ->
      case when(shipment.state) {
        True ->
          shipping.Data(shipments: table.insert(
            data.shipments,
            order,
            to(shipment),
          ))
        False -> data
      }
    Error(Nil) -> data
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
  data: shipping.Data,
  tracking: String,
  from: fn(shipping.ShipState) -> Bool,
  to: shipping.ShipState,
) -> shipping.Data {
  shipping.Data(
    shipments: table.map_values(data.shipments, with: fn(_order, shipment) {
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
  shipping.Data,
  Event,
  shared.Caller,
  AddressChange,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(shared.Customer, [shared.Staff]),
    validates: [
      tazuna.rule("address_is_given", fn(payload: AddressChange) {
        payload.address != ""
      }),
    ],
    decide: fn(
      ctx: tazuna.CommandContext(shipping.Data, shared.Caller, AddressChange),
    ) {
      use shipment <- table.lookup(
        ctx.data.shipments,
        ctx.payload.order,
        or: UnknownShipment,
      )
      use <- tazuna.require(
        shipment.state == shipping.Pending || shipment.state == shipping.Stuck,
        or: AlreadyBooked,
      )
      Ok([AddressChanged(ctx.payload.order, ctx.payload.address)])
    },
    ensures: [
      tazuna.rule(
        "the_parcel_goes_to_the_new_address",
        fn(after: tazuna.After(shipping.Data, shared.Caller, AddressChange)) {
          case table.get(after.data.shipments, after.ctx.payload.order) {
            Ok(shipment) -> shipment.address == after.ctx.payload.address
            Error(Nil) -> False
          }
        },
      ),
    ],
  )
}

/// Staff book a stuck parcel again, usually after fixing its address.
pub fn rebook() -> tazuna.Command(
  shipping.Data,
  Event,
  shared.Caller,
  tazuna.Id,
  Rejection,
  tazuna.OutsideOnly,
) {
  tazuna.command(
    callers: tazuna.outside(shared.Staff, []),
    validates: [],
    decide: fn(
      ctx: tazuna.CommandContext(shipping.Data, shared.Caller, tazuna.Id),
    ) {
      use shipment <- table.lookup(
        ctx.data.shipments,
        ctx.payload,
        or: UnknownShipment,
      )
      use <- tazuna.require(shipment.state == shipping.Stuck, or: NotStuck)
      Ok([Rebooked(ctx.payload)])
    },
    ensures: [
      tazuna.rule(
        "the_parcel_is_booked_again",
        fn(after: tazuna.After(shipping.Data, shared.Caller, tazuna.Id)) {
          state_of(after.data, after.ctx.payload)
          == option.Some(shipping.Booking)
        },
      ),
    ],
  )
}

fn state_of(
  data: shipping.Data,
  order: tazuna.Id,
) -> option.Option(shipping.ShipState) {
  case table.get(data.shipments, order) {
    Ok(shipment) -> option.Some(shipment.state)
    Error(Nil) -> option.None
  }
}

pub fn report_late() -> tazuna.Command(
  shipping.Data,
  Event,
  shared.Caller,
  tazuna.Id,
  Rejection,
  tazuna.OwnAllowed,
) {
  tazuna.command(
    callers: tazuna.own(),
    validates: [],
    decide: fn(
      ctx: tazuna.CommandContext(shipping.Data, shared.Caller, tazuna.Id),
    ) {
      use shipment <- table.lookup(
        ctx.data.shipments,
        ctx.payload,
        or: UnknownShipment,
      )
      use <- tazuna.require(travelling(shipment.state), or: NotInTransit)
      Ok([ParcelLate(ctx.payload)])
    },
    ensures: [],
  )
}

pub fn tracking() -> tazuna.Query(
  shipping.Data,
  shared.Caller,
  tazuna.Id,
  option.Option(String),
  tazuna.OutsideOnly,
) {
  tazuna.query(
    callers: tazuna.outside(shared.Customer, [shared.Staff]),
    validates: [],
    resolve: fn(
      ctx: tazuna.QueryContext(shipping.Data, shared.Caller, tazuna.Id),
    ) {
      case table.get(ctx.data.shipments, ctx.payload) {
        Ok(shipment) -> shipment.tracking
        Error(Nil) -> option.None
      }
    },
  )
}

/// One instance per parcel being booked: it asks the carrier for a label.
fn booking() -> tazuna.Machine(shipping.Data, Event, tazuna.Id, Booking) {
  tazuna.machine(
    name: "booking",
    instances: fn(data: shipping.Data) {
      table.keys(
        table.filter(data.shipments, keeping: fn(_order, shipment) {
          shipment.state == shipping.Booking
        }),
      )
    },
    initial: Requesting,
    on: fn(_ctx, _event) { tazuna.Stay },
    timers: tazuna.no_timers(),
    entry: fn(ctx) {
      let order = ctx.key
      case table.get(ctx.data.shipments, order) {
        Ok(shipment) -> [
          tazuna.request_external_command(
            command: carrier.book(),
            payload: carrier.Parcel(
              order: order,
              address: shipment.address,
              items: shipment.items,
            ),
            on_response: fn(response) {
              case response {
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
fn delivery_watch() -> tazuna.Machine(shipping.Data, Event, tazuna.Id, Transit) {
  tazuna.machine(
    name: "delivery_watch",
    instances: fn(data: shipping.Data) {
      table.keys(
        table.filter(data.shipments, keeping: fn(_order, shipment) {
          travelling(shipment.state)
        }),
      )
    },
    initial: InTransit,
    on: fn(_ctx, _event) { tazuna.Stay },
    timers: tazuna.timers(
      due: fn(ctx: tazuna.TimerContext(shipping.Data, tazuna.Id, Transit)) {
        case ctx.state, table.get(ctx.data.shipments, ctx.key) {
          InTransit, Ok(shipment) ->
            option.Some(tazuna.Timer(at: shipment.late_at, enter: Late))
          _, _ -> option.None
        }
      },
      lateness: tazuna.late_by_at_most(duration.milliseconds(0)),
    ),
    entry: fn(ctx) {
      case ctx.state {
        InTransit -> []
        Late -> [
          tazuna.request_command(
            command: report_late(),
            payload: ctx.key,
            on_response: fn(_response) { [] },
          ),
        ]
      }
    },
    invariants: [
      tazuna.rule(
        "a_parcel_on_its_way_has_a_tracking_number",
        fn(ctx: tazuna.MachineContext(shipping.Data, tazuna.Id, Transit)) {
          case table.get(ctx.data.shipments, ctx.key) {
            Ok(shipment) -> shipment.tracking != option.None
            Error(Nil) -> False
          }
        },
      ),
      tazuna.rule(
        "a_late_parcel_is_reported",
        fn(ctx: tazuna.MachineContext(shipping.Data, tazuna.Id, Transit)) {
          case ctx.state, table.get(ctx.data.shipments, ctx.key) {
            Late, Ok(shipment) -> shipment.reported_late
            _, _ -> True
          }
        },
      ),
    ],
  )
}

/// Tells the customer their parcel is late.
fn apologise() -> tazuna.Reaction(shipping.Data, Event) {
  tazuna.reaction(
    name: "apologise",
    react: fn(ctx: tazuna.ReactionContext(shipping.Data), event) {
      case event {
        ParcelLate(order) ->
          case table.get(ctx.data.shipments, order) {
            Ok(shipment) -> [
              tazuna.request_external_command(
                command: mailer.send(),
                payload: mailer.Mail(
                  to: shipment.email,
                  subject: "Your parcel is late",
                  body: "We are sorry: your parcel to "
                    <> shipment.address
                    <> " is taking longer than planned.",
                ),
                on_response: fn(_response) { [] },
              ),
            ]
            Error(Nil) -> []
          }
        _ -> []
      }
    },
  )
}

fn invariants() -> List(tazuna.Rule(shipping.Data)) {
  [
    tazuna.rule("every_parcel_has_an_address", fn(data: shipping.Data) {
      table.all(data.shipments, satisfying: fn(_order, shipment) {
        shipment.address != ""
      })
    }),
    tazuna.rule("every_parcel_holds_an_item", fn(data: shipping.Data) {
      table.all(data.shipments, satisfying: fn(_order, shipment) {
        shipment.items >= 1
      })
    }),
    tazuna.rule(
      "a_booked_parcel_has_a_tracking_number",
      fn(data: shipping.Data) {
        table.all(data.shipments, satisfying: fn(_order, shipment) {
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
  shipping.Data,
  Event,
) {
  tazuna.deadline(
    name: "a_booked_parcel_arrives_returns_or_is_late_within_5_days",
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
    at: fn(data: shipping.Data, trigger) {
      case trigger {
        LabelIssued(order:, tracking:) ->
          case table.get(data.shipments, order) {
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
    bounds: tazuna.bounds(max_items: 2, except: [
      tazuna.bound(
        of: tazuna.table_field(fn(data: shipping.Data) { data.shipments }),
        max_items: 3,
      ),
    ]),
    explore: tazuna.explore(
      max_depth: 6,
      max_states: 800,
      items_at_most: 2,
      advances: [],
      values: [
        // Every parcel holds an item and has an address: 0 and 1 units, "" and an
        // address. Scans try the label's tracking number and another.
        tazuna.values(
          of: tazuna.topic_input(orders.order_placed_events()),
          ints: [0, 1],
          strings: ["", "1 Chome"],
          dates: [],
          outside_ids: 1,
        ),
        tazuna.values(
          of: tazuna.topic_input(payments.payment_outcome_events()),
          ints: [1],
          strings: ["declined"],
          dates: [],
          outside_ids: 1,
        ),
        tazuna.values(
          of: tazuna.topic_input(orders.order_cancelled_events()),
          ints: [],
          strings: ["cancelled by customer"],
          dates: [],
          outside_ids: 1,
        ),
        tazuna.values(
          of: tazuna.topic_input(carrier.scan_events()),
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
    search: tazuna.search(max_steps: 4),
  )
}

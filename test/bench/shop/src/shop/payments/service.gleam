//// Payments: once inventory reserves an order, payments asks the gateway
//// for the customer's fraud score, then charges the order's total. A
//// cancelled order is voided before the charge or refunded after it. Each
//// gateway call gives up after two minutes.

import gleam/option
import shop/inventory
import shop/orders
import shop/payment_gateway
import shop/payments
import shop/shared
import tazuna
import tazuna/bag
import tazuna/duration
import tazuna/instant
import tazuna/table

pub type Event {
  Ordered(placed: orders.OrderPlaced)
  StockHeld(reservation: inventory.Reservation)
  Withdrawn(cancelled: orders.OrderCancelled)
  ScreeningStarted(order: tazuna.Id)
  RiskScored(order: tazuna.Id, score: Int)
  ChargeSucceeded(order: tazuna.Id, transaction: String)
  ChargeFailed(order: tazuna.Id, reason: String)
  PaymentVoided(order: tazuna.Id)
  RefundStarted(order: tazuna.Id)
  RefundSucceeded(order: tazuna.Id)
  RefundFailed(order: tazuna.Id)
}

pub type Rejection {
  UnknownPayment
  NotAwaiting
  NotCaptured
  NotFailed
  Settled
  NotCalling
}

pub type Call {
  Calling
  TimedOut
}

const riskiest: Int = 80

pub fn service() -> tazuna.Service(payments.Data) {
  tazuna.service(
    name: "payments",
    initial: payments.Data(payments: table.new()),
    apply: apply,
    declarations: [
      tazuna.declare_command(start_screening()),
      tazuna.declare_command(retry_payment()),
      tazuna.declare_command(refund_payment()),
      tazuna.declare_command(withdraw()),
      tazuna.declare_command(give_up()),
      tazuna.declare_query(payment_state()),
      tazuna.declare_topic(payments.payment_outcome_events()),
    ],
    subscriptions: [
      tazuna.subscribe(to: orders.order_placed_events(), wrap: Ordered),
      tazuna.subscribe(to: inventory.reservation_events(), wrap: StockHeld),
      tazuna.subscribe(to: orders.order_cancelled_events(), wrap: Withdrawn),
    ],
    machines: [tazuna.any_machine(gateway_call())],
    reactions: [charge_flow()],
    invariants: invariants(),
    deadlines: [screening_ends_within_5_minutes()],
    cascade_limit: 2,
  )
}

fn apply(
  ctx: tazuna.ApplyContext(payments.Data),
  event: Event,
) -> payments.Data {
  let data = ctx.data
  let gives_up = instant.add(ctx.now, duration.minutes(2))
  case event {
    Ordered(placed) ->
      case table.get(data.payments, placed.order) {
        Ok(_) -> data
        Error(Nil) ->
          payments.Data(payments: table.insert(
            data.payments,
            placed.order,
            payments.Payment(
              customer: placed.customer,
              amount: placed.total,
              state: payments.Awaiting,
              transaction: option.None,
              call_by: ctx.now,
            ),
          ))
      }
    StockHeld(_) | Withdrawn(_) -> data
    ScreeningStarted(order) ->
      update(
        data,
        order,
        [payments.Awaiting, payments.Failed],
        calls(payments.Screening, gives_up),
      )
    RiskScored(order, score) ->
      case score <= riskiest {
        True ->
          update(
            data,
            order,
            [payments.Screening],
            calls(payments.Charging, gives_up),
          )
        False ->
          update(data, order, [payments.Screening], moved(payments.Failed))
      }
    ChargeSucceeded(order, transaction) ->
      update(data, order, [payments.Charging], fn(payment) {
        payments.Payment(
          ..payment,
          state: payments.Captured,
          transaction: option.Some(transaction),
        )
      })
    ChargeFailed(order, _reason) ->
      update(
        data,
        order,
        [payments.Screening, payments.Charging],
        moved(payments.Failed),
      )
    PaymentVoided(order) ->
      update(
        data,
        order,
        [
          payments.Awaiting,
          payments.Screening,
          payments.Charging,
          payments.Failed,
        ],
        moved(payments.Voided),
      )
    RefundStarted(order) ->
      update(
        data,
        order,
        [payments.Captured],
        calls(payments.Refunding, gives_up),
      )
    RefundSucceeded(order) ->
      update(data, order, [payments.Refunding], moved(payments.Refunded))
    RefundFailed(order) ->
      update(data, order, [payments.Refunding], moved(payments.Captured))
  }
}

fn update(
  data: payments.Data,
  order: tazuna.Id,
  from: List(payments.PayState),
  change: fn(payments.Payment) -> payments.Payment,
) -> payments.Data {
  case table.get(data.payments, order) {
    Ok(payment) ->
      case bag.contains(bag.from_list(from), payment.state) {
        True ->
          payments.Data(payments: table.insert(
            data.payments,
            order,
            change(payment),
          ))
        False -> data
      }
    Error(Nil) -> data
  }
}

/// Moves the payment to a state that calls the gateway, which gives up at
/// `until`.
fn calls(
  to: payments.PayState,
  until: instant.Instant,
) -> fn(payments.Payment) -> payments.Payment {
  fn(payment) { payments.Payment(..payment, state: to, call_by: until) }
}

fn moved(to: payments.PayState) -> fn(payments.Payment) -> payments.Payment {
  fn(payment) { payments.Payment(..payment, state: to) }
}

pub fn start_screening() -> tazuna.Command(
  payments.Data,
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
      ctx: tazuna.CommandContext(payments.Data, shared.Caller, tazuna.Id),
    ) {
      use payment <- table.lookup(
        ctx.data.payments,
        ctx.payload,
        or: UnknownPayment,
      )
      use <- tazuna.require(payment.state == payments.Awaiting, or: NotAwaiting)
      Ok([ScreeningStarted(ctx.payload)])
    },
    ensures: [
      tazuna.rule(
        "the_payment_is_screened",
        fn(after: tazuna.After(payments.Data, shared.Caller, tazuna.Id)) {
          state_of(after.data, after.ctx.payload)
          == option.Some(payments.Screening)
        },
      ),
    ],
  )
}

fn state_of(
  data: payments.Data,
  order: tazuna.Id,
) -> option.Option(payments.PayState) {
  case table.get(data.payments, order) {
    Ok(payment) -> option.Some(payment.state)
    Error(Nil) -> option.None
  }
}

/// Staff try a failed payment again from the fraud check.
pub fn retry_payment() -> tazuna.Command(
  payments.Data,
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
      ctx: tazuna.CommandContext(payments.Data, shared.Caller, tazuna.Id),
    ) {
      use payment <- table.lookup(
        ctx.data.payments,
        ctx.payload,
        or: UnknownPayment,
      )
      use <- tazuna.require(payment.state == payments.Failed, or: NotFailed)
      Ok([ScreeningStarted(ctx.payload)])
    },
    ensures: [
      tazuna.rule(
        "the_payment_is_screened",
        fn(after: tazuna.After(payments.Data, shared.Caller, tazuna.Id)) {
          state_of(after.data, after.ctx.payload)
          == option.Some(payments.Screening)
        },
      ),
    ],
  )
}

pub fn refund_payment() -> tazuna.Command(
  payments.Data,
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
      ctx: tazuna.CommandContext(payments.Data, shared.Caller, tazuna.Id),
    ) {
      use payment <- table.lookup(
        ctx.data.payments,
        ctx.payload,
        or: UnknownPayment,
      )
      use <- tazuna.require(payment.state == payments.Captured, or: NotCaptured)
      Ok([RefundStarted(ctx.payload)])
    },
    ensures: [
      tazuna.rule(
        "the_refund_runs",
        fn(after: tazuna.After(payments.Data, shared.Caller, tazuna.Id)) {
          state_of(after.data, after.ctx.payload)
          == option.Some(payments.Refunding)
        },
      ),
    ],
  )
}

/// A cancelled order: refund what was taken, void what was not.
pub fn withdraw() -> tazuna.Command(
  payments.Data,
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
      ctx: tazuna.CommandContext(payments.Data, shared.Caller, tazuna.Id),
    ) {
      use payment <- table.lookup(
        ctx.data.payments,
        ctx.payload,
        or: UnknownPayment,
      )
      case payment.state {
        payments.Captured -> Ok([RefundStarted(ctx.payload)])
        payments.Awaiting
        | payments.Screening
        | payments.Charging
        | payments.Failed -> Ok([PaymentVoided(ctx.payload)])
        payments.Voided | payments.Refunding | payments.Refunded ->
          Error(Settled)
      }
    },
    ensures: [
      tazuna.rule(
        "nothing_more_is_charged",
        fn(after: tazuna.After(payments.Data, shared.Caller, tazuna.Id)) {
          state_of(after.data, after.ctx.payload)
          == option.Some(payments.Voided)
          || state_of(after.data, after.ctx.payload)
          == option.Some(payments.Refunding)
        },
      ),
    ],
  )
}

/// A gateway call that took too long fails the step it was for.
pub fn give_up() -> tazuna.Command(
  payments.Data,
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
      ctx: tazuna.CommandContext(payments.Data, shared.Caller, tazuna.Id),
    ) {
      use payment <- table.lookup(
        ctx.data.payments,
        ctx.payload,
        or: UnknownPayment,
      )
      case payment.state {
        payments.Screening | payments.Charging ->
          Ok([ChargeFailed(ctx.payload, "gateway timeout")])
        payments.Refunding -> Ok([RefundFailed(ctx.payload)])
        _ -> Error(NotCalling)
      }
    },
    ensures: [],
  )
}

pub fn payment_state() -> tazuna.Query(
  payments.Data,
  shared.Caller,
  tazuna.Id,
  option.Option(payments.PayState),
  tazuna.OutsideOnly,
) {
  tazuna.query(
    callers: tazuna.outside(shared.Staff, []),
    validates: [],
    resolve: fn(ctx) { state_of(ctx.data, ctx.payload) },
  )
}

/// One instance per payment waiting on the gateway. Entering `Calling` makes
/// the call the payment's state needs; a fraud score that lets the charge go
/// ahead enters `Calling` again for the charge.
fn gateway_call() -> tazuna.Machine(payments.Data, Event, tazuna.Id, Call) {
  tazuna.machine(
    name: "gateway_call",
    instances: fn(data: payments.Data) {
      table.keys(
        table.filter(data.payments, keeping: fn(_order, payment) {
          calling(payment.state)
        }),
      )
    },
    initial: Calling,
    on: fn(ctx, event) {
      case event {
        RiskScored(order:, ..) if order == ctx.key -> tazuna.Enter(Calling)
        _ -> tazuna.Stay
      }
    },
    timers: tazuna.timers(
      due: fn(ctx: tazuna.TimerContext(payments.Data, tazuna.Id, Call)) {
        case ctx.state, table.get(ctx.data.payments, ctx.key) {
          Calling, Ok(payment) ->
            option.Some(tazuna.Timer(at: payment.call_by, enter: TimedOut))
          _, _ -> option.None
        }
      },
      lateness: tazuna.late_by_at_most(duration.milliseconds(0)),
    ),
    entry: fn(ctx) {
      let order = ctx.key
      case ctx.state, table.get(ctx.data.payments, order) {
        Calling, Ok(payment) ->
          case payment.state {
            payments.Screening -> [
              tazuna.request_external_query(
                query: payment_gateway.risk_score(),
                payload: payment_gateway.RiskQuestion(
                  customer: payment.customer,
                  amount: payment.amount,
                ),
                on_response: fn(score) { [RiskScored(order, score)] },
              ),
            ]
            payments.Charging -> [
              tazuna.request_external_command(
                command: payment_gateway.charge(),
                payload: payment_gateway.Charge(
                  order: order,
                  amount: payment.amount,
                  currency: "JPY",
                ),
                on_response: fn(response) {
                  case response {
                    Ok(receipt) -> [
                      ChargeSucceeded(order, receipt.transaction),
                    ]
                    Error(payment_gateway.CardDeclined(code)) -> [
                      ChargeFailed(order, "card declined: " <> code),
                    ]
                    Error(payment_gateway.GatewayDown) -> [
                      ChargeFailed(order, "gateway down"),
                    ]
                  }
                },
              ),
            ]
            payments.Refunding ->
              case payment.transaction {
                option.Some(transaction) -> [
                  tazuna.request_external_command(
                    command: payment_gateway.refund(),
                    payload: payment_gateway.Refund(
                      transaction: transaction,
                      amount: payment.amount,
                    ),
                    on_response: fn(response) {
                      case response {
                        Ok(Nil) -> [RefundSucceeded(order)]
                        Error(_) -> [RefundFailed(order)]
                      }
                    },
                  ),
                ]
                option.None -> []
              }
            _ -> []
          }
        TimedOut, _ -> [
          tazuna.request_command(
            command: give_up(),
            payload: order,
            on_response: fn(_response) { [] },
          ),
        ]
        _, _ -> []
      }
    },
    invariants: [
      tazuna.rule(
        "a_timed_out_call_is_already_given_up",
        fn(ctx: tazuna.MachineContext(payments.Data, tazuna.Id, Call)) {
          ctx.state == Calling
        },
      ),
      tazuna.rule(
        "a_call_waits_no_longer_than_its_time",
        fn(ctx: tazuna.MachineContext(payments.Data, tazuna.Id, Call)) {
          case table.get(ctx.data.payments, ctx.key) {
            Ok(payment) -> !instant.is_after(ctx.now, payment.call_by)
            Error(Nil) -> True
          }
        },
      ),
    ],
  )
}

fn calling(state: payments.PayState) -> Bool {
  state == payments.Screening
  || state == payments.Charging
  || state == payments.Refunding
}

fn charge_flow() -> tazuna.Reaction(payments.Data, Event) {
  tazuna.reaction(name: "charge_flow", react: fn(ctx, event) {
    case event {
      StockHeld(inventory.Reserved(order)) -> [
        tazuna.request_command(
          command: start_screening(),
          payload: order,
          on_response: fn(_response) { [] },
        ),
      ]
      Withdrawn(cancelled) ->
        case state_of(ctx.data, cancelled.order) {
          option.Some(_) -> [
            tazuna.request_command(
              command: withdraw(),
              payload: cancelled.order,
              on_response: fn(_response) { [] },
            ),
          ]
          option.None -> []
        }
      _ -> []
    }
  })
}

fn invariants() -> List(tazuna.Rule(payments.Data)) {
  [
    tazuna.rule("every_amount_is_positive", fn(data: payments.Data) {
      table.all(data.payments, satisfying: fn(_order, payment) {
        payment.amount > 0
      })
    }),
    tazuna.rule("money_taken_has_a_transaction", fn(data: payments.Data) {
      table.all(data.payments, satisfying: fn(_order, payment) {
        case payment.state {
          payments.Captured | payments.Refunding | payments.Refunded ->
            payment.transaction != option.None
          _ -> True
        }
      })
    }),
  ]
}

fn screening_ends_within_5_minutes() -> tazuna.Deadline(payments.Data, Event) {
  tazuna.deadline(
    name: "screening_ends_within_5_minutes",
    after: fn(event) {
      case event {
        ScreeningStarted(..) -> True
        _ -> False
      }
    },
    then: fn(trigger, event) {
      case trigger, event {
        ScreeningStarted(order:), ChargeSucceeded(order: done, ..) ->
          done == order
        ScreeningStarted(order:), ChargeFailed(order: done, ..) -> done == order
        ScreeningStarted(order:), PaymentVoided(order: done) -> done == order
        _, _ -> False
      }
    },
    within: duration.minutes(5),
    at: fn(data: payments.Data, trigger) {
      case trigger {
        ScreeningStarted(order:) ->
          case table.get(data.payments, order) {
            Ok(payment) ->
              case payment.state {
                payments.Screening ->
                  option.Some(instant.add(payment.call_by, duration.minutes(2)))
                payments.Charging -> option.Some(payment.call_by)
                _ -> option.None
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
        of: tazuna.table_field(fn(data: payments.Data) { data.payments }),
        max_items: 3,
      ),
    ]),
    explore: tazuna.explore(
      max_depth: 6,
      max_states: 10_000,
      items_at_most: 2,
      advances: [],
      values: [
        // Every amount is positive, a score up to 80 lets the charge go ahead, and
        // the gateway scores 0 to 100.
        tazuna.values(
          of: tazuna.topic_input(orders.order_placed_events()),
          ints: [0, 1],
          strings: ["MUG-01"],
          dates: [],
          outside_ids: 1,
        ),
        tazuna.values(
          of: tazuna.topic_input(inventory.reservation_events()),
          ints: [],
          strings: ["MUG-01"],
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
          of: tazuna.external_query_input(payment_gateway.risk_score()),
          ints: [0, 80, 81, 100],
          strings: [],
          dates: [],
          outside_ids: 0,
        ),
        tazuna.values(
          of: tazuna.external_command_input(payment_gateway.charge()),
          ints: [],
          strings: ["TX-1"],
          dates: [],
          outside_ids: 0,
        ),
        tazuna.values(
          of: tazuna.external_command_input(payment_gateway.refund()),
          ints: [],
          strings: ["declined"],
          dates: [],
          outside_ids: 0,
        ),
        tazuna.values(
          of: tazuna.command_input(refund_payment()),
          ints: [],
          strings: [],
          dates: [],
          outside_ids: 1,
        ),
        tazuna.values(
          of: tazuna.command_input(retry_payment()),
          ints: [],
          strings: [],
          dates: [],
          outside_ids: 1,
        ),
        tazuna.values(
          of: tazuna.query_input(payment_state()),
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

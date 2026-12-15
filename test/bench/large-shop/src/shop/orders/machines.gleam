//// Orders' machines: the due time of each open order's payment, and the
//// flow of each order from checkout to the end of its return window.

import gleam/option
import shop/orders
import shop/orders/commands
import shop/orders/state
import tazuna
import tazuna/duration
import tazuna/table

pub type Window {
  Running
  Passed
}

pub fn payment_window() -> tazuna.Machine(orders.Data, state.Event) {
  tazuna.machine(
    instances: fn(data: orders.Data) {
      table.keys(
        table.filter(data.orders, keeping: fn(_order, found) {
          state.is_open(found.status)
        }),
      )
    },
    initial: Running,
    on: fn(_ctx: tazuna.MachineContext(orders.Data, tazuna.Id, Window), _event) {
      tazuna.Stay
    },
    timers: tazuna.timers(
      due: fn(ctx: tazuna.TimerContext(orders.Data, tazuna.Id, Window)) {
        case ctx.state, table.get(ctx.data.orders, ctx.key) {
          Running, Ok(found) ->
            option.Some(tazuna.Timer(at: found.pay_by, enter: Passed))
          _, _ -> option.None
        }
      },
      lateness: tazuna.late_by_at_most(lateness_bound()),
    ),
    entry: fn(ctx: tazuna.MachineContext(orders.Data, tazuna.Id, Window)) {
      case ctx.state {
        Running -> []
        Passed -> [
          tazuna.request_command(
            command: commands.cancel_order_for_reason(),
            payload: commands.Cancellation(
              order: ctx.key,
              reason: orders.NotPaidInTime,
            ),
            on_response: fn(_response) { [] },
          ),
        ]
      }
    },
    invariants: [
      tazuna.rule(
        "a_passed_payment_window_has_cancelled_its_order",
        fn(ctx: tazuna.MachineContext(orders.Data, tazuna.Id, Window)) {
          ctx.state == Running
        },
      ),
    ],
  )
}

pub type Phase {
  Checkout
  Placed
  Paid
  InTransit
  Delivered
  ReturnOpen
  Finished
  /// The return window passed with no return open.
  WindowClosed
  /// An accepted return did not come back in time.
  ReturnOverdue
}

pub fn order_flow() -> tazuna.Machine(orders.Data, state.Event) {
  tazuna.machine(
    instances: fn(data: orders.Data) { table.keys(data.orders) },
    initial: Checkout,
    on: fn(ctx: tazuna.MachineContext(orders.Data, tazuna.Id, Phase), _event) {
      case table.get(ctx.data.orders, ctx.key) {
        Ok(found) ->
          case phase_of(found.status) {
            phase if phase != ctx.state -> tazuna.Enter(phase)
            _ -> tazuna.Stay
          }
        Error(Nil) -> tazuna.Stay
      }
    },
    timers: tazuna.timers(
      due: fn(ctx: tazuna.TimerContext(orders.Data, tazuna.Id, Phase)) {
        case ctx.state {
          Delivered ->
            case table.get(ctx.data.orders, ctx.key) {
              Ok(found) ->
                option.Some(tazuna.Timer(
                  at: found.return_by,
                  enter: WindowClosed,
                ))
              Error(Nil) -> option.None
            }
          ReturnOpen ->
            case table.get(ctx.data.returns, ctx.key) {
              Ok(request) if request.status == orders.Accepted ->
                option.Some(tazuna.Timer(
                  at: request.ship_back_by,
                  enter: ReturnOverdue,
                ))
              _ -> option.None
            }
          _ -> option.None
        }
      },
      lateness: tazuna.late_by_at_most(duration.hours(1)),
    ),
    entry: fn(ctx: tazuna.MachineContext(orders.Data, tazuna.Id, Phase)) {
      case ctx.state {
        WindowClosed -> [
          tazuna.request_command(
            command: commands.close_order(),
            payload: ctx.key,
            on_response: fn(_response) { [] },
          ),
        ]
        ReturnOverdue -> [
          tazuna.request_command(
            command: commands.expire_return(),
            payload: ctx.key,
            on_response: fn(_response) { [] },
          ),
        ]
        _ -> []
      }
    },
    invariants: [
      tazuna.rule(
        "the_phase_follows_the_order",
        fn(ctx: tazuna.MachineContext(orders.Data, tazuna.Id, Phase)) {
          case table.get(ctx.data.orders, ctx.key) {
            Ok(found) -> phase_of(found.status) == ctx.state
            Error(Nil) -> False
          }
        },
      ),
    ],
  )
}

fn phase_of(status: orders.Status) -> Phase {
  case status {
    orders.Draft -> Checkout
    orders.AwaitingStock | orders.AwaitingPayment -> Placed
    orders.Confirmed -> Paid
    orders.Shipped -> InTransit
    orders.Delivered -> Delivered
    orders.ReturnRequested -> ReturnOpen
    orders.Returned | orders.Closed | orders.Cancelled(..) -> Finished
  }
}

pub fn lateness_bound() -> duration.Duration {
  duration.minutes(1)
}

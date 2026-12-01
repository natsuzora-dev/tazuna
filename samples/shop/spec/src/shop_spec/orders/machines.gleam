import gleam/option.{None, Some}
import shop_spec/orders/commands.{Cancellation}
import shop_spec/orders/state.{type Records, NotPaidInTime}
import tazuna.{type Id, type TimerContext}
import tazuna/duration
import tazuna/table

/// The phase of an open order's payment deadline.
pub type Deadline {
  Running
  Passed
}

/// One instance per open order. When its pay-by time passes, the order is
/// cancelled.
pub fn payment_deadline() -> tazuna.Machine(Records, state.Event, Id, Deadline) {
  tazuna.machine(
    name: "payment deadline",
    instances: fn(records: Records) {
      table.keys(
        table.filter(records.orders, keeping: fn(_id, order) {
          state.is_open(order.status)
        }),
      )
    },
    initial: Running,
    on: fn(_ctx, _event) { tazuna.Stay },
    timer: tazuna.timer(
      due: fn(ctx: TimerContext(Records, Id, Deadline)) {
        case ctx.state, table.get(ctx.records.orders, ctx.key) {
          Running, Some(order) ->
            Some(tazuna.Timer(at: order.pay_by, enter: Passed))
          _, _ -> None
        }
      },
      firing: tazuna.late_by_at_most(firing_bound()),
    ),
    effect: fn(ctx) {
      case ctx.state {
        Running -> None
        Passed ->
          Some(
            tazuna.send_command(
              command: commands.cancel_for_reason(),
              input: Cancellation(order: ctx.key, reason: NotPaidInTime),
              on_answer: fn(_answer) { [] },
            ),
          )
      }
    },
    invariants: fn(ctx) {
      [#("a passed deadline has cancelled its order", ctx.state == Running)]
    },
  )
}

/// How late the scheduler runs a passed payment deadline at most. The web
/// app's scheduler wakes every five seconds; a minute leaves room for a slow
/// wake-up.
pub fn firing_bound() -> duration.Duration {
  duration.minutes(1)
}

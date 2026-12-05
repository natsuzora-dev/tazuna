//// Orders' machine: the payment deadline of each open order.

import gleam/option
import shop_spec/orders/commands
import shop_spec/orders/state.{type Event, type Records}
import tazuna.{type Id, type Machine, type MachineContext, type TimerContext}
import tazuna/duration.{type Duration}
import tazuna/table

/// The phase of an open order's payment deadline.
pub type Phase {
  Running
  Passed
}

/// One instance per open order. When its pay-by time passes, the order is
/// cancelled.
pub fn payment_deadline() -> Machine(Records, Event, Id, Phase) {
  tazuna.machine(
    name: "payment deadline",
    instances: fn(records: Records) {
      table.keys(
        table.filter(records.orders, keeping: fn(_order, found) {
          state.is_open(found.status)
        }),
      )
    },
    initial: Running,
    on: fn(_ctx: MachineContext(Records, Id, Phase), _event) { tazuna.Stay },
    timers: tazuna.timers(
      due: fn(ctx: TimerContext(Records, Id, Phase)) {
        case ctx.state, table.get(ctx.records.orders, ctx.key) {
          Running, Ok(found) ->
            option.Some(tazuna.Timer(at: found.pay_by, enter: Passed))
          _, _ -> option.None
        }
      },
      firing: tazuna.late_by_at_most(firing_bound()),
    ),
    effect: fn(ctx: MachineContext(Records, Id, Phase)) {
      case ctx.state {
        Running -> []
        Passed -> [
          tazuna.send_command(
            command: commands.cancel_order_for_reason(),
            input: commands.Cancellation(
              order: ctx.key,
              reason: state.NotPaidInTime,
            ),
            on_answer: fn(_answer) { [] },
          ),
        ]
      }
    },
    invariants: fn(ctx: MachineContext(Records, Id, Phase)) {
      [#("a passed deadline has cancelled its order", ctx.state == Running)]
    },
  )
}

/// How late the scheduler runs a passed payment deadline at most. The web
/// app's scheduler wakes every five seconds; a minute leaves room for a slow
/// wake-up.
pub fn firing_bound() -> Duration {
  duration.minutes(1)
}

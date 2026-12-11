//// Orders' machine: the payment deadline of each open order.

import gleam/option
import shop_spec/orders
import shop_spec/orders/commands
import shop_spec/orders/state
import tazuna
import tazuna/duration
import tazuna/table

pub type Phase {
  Running
  Passed
}

pub fn payment_deadline() -> tazuna.Machine(
  orders.Records,
  state.Event,
  tazuna.Id,
  Phase,
) {
  tazuna.machine(
    name: "payment deadline",
    instances: fn(records: orders.Records) {
      table.keys(
        table.filter(records.orders, keeping: fn(_order, found) {
          state.is_open(found.status)
        }),
      )
    },
    initial: Running,
    on: fn(
      _ctx: tazuna.MachineContext(orders.Records, tazuna.Id, Phase),
      _event,
    ) {
      tazuna.Stay
    },
    timers: tazuna.timers(
      due: fn(ctx: tazuna.TimerContext(orders.Records, tazuna.Id, Phase)) {
        case ctx.state, table.get(ctx.records.orders, ctx.key) {
          Running, Ok(found) ->
            option.Some(tazuna.Timer(at: found.pay_by, enter: Passed))
          _, _ -> option.None
        }
      },
      firing: tazuna.late_by_at_most(firing_bound()),
    ),
    effect: fn(ctx: tazuna.MachineContext(orders.Records, tazuna.Id, Phase)) {
      case ctx.state {
        Running -> []
        Passed -> [
          tazuna.send_command(
            command: commands.cancel_order_for_reason(),
            input: commands.Cancellation(
              order: ctx.key,
              reason: orders.NotPaidInTime,
            ),
            on_answer: fn(_answer) { [] },
          ),
        ]
      }
    },
    invariants: [
      tazuna.rule(
        "a passed deadline has cancelled its order",
        fn(ctx: tazuna.MachineContext(orders.Records, tazuna.Id, Phase)) {
          ctx.state == Running
        },
      ),
    ],
  )
}

pub fn firing_bound() -> duration.Duration {
  duration.minutes(1)
}

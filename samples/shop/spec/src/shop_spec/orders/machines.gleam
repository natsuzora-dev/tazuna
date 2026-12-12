//// Orders' machine: the due time of each open order's payment.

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
  orders.Data,
  state.Event,
  tazuna.Id,
  Phase,
) {
  tazuna.machine(
    name: "payment_deadline",
    instances: fn(data: orders.Data) {
      table.keys(
        table.filter(data.orders, keeping: fn(_order, found) {
          state.is_open(found.status)
        }),
      )
    },
    initial: Running,
    on: fn(_ctx: tazuna.MachineContext(orders.Data, tazuna.Id, Phase), _event) {
      tazuna.Stay
    },
    timers: tazuna.timers(
      due: fn(ctx: tazuna.TimerContext(orders.Data, tazuna.Id, Phase)) {
        case ctx.state, table.get(ctx.data.orders, ctx.key) {
          Running, Ok(found) ->
            option.Some(tazuna.Timer(at: found.pay_by, enter: Passed))
          _, _ -> option.None
        }
      },
      lateness: tazuna.late_by_at_most(lateness_bound()),
    ),
    entry: fn(ctx: tazuna.MachineContext(orders.Data, tazuna.Id, Phase)) {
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
        "a_passed_deadline_has_cancelled_its_order",
        fn(ctx: tazuna.MachineContext(orders.Data, tazuna.Id, Phase)) {
          ctx.state == Running
        },
      ),
    ],
  )
}

pub fn lateness_bound() -> duration.Duration {
  duration.minutes(1)
}

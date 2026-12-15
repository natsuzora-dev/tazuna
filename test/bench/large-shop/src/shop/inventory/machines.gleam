//// Inventory's machine: tells the staff when a reorder is late.

import gleam/option
import shop/inventory
import shop/inventory/state
import shop/mailer
import tazuna
import tazuna/duration
import tazuna/table

pub type Wait {
  Waiting
  Overdue
}

pub fn reorder_followup() -> tazuna.Machine(inventory.Data, state.Event) {
  tazuna.machine(
    instances: fn(data: inventory.Data) {
      table.keys(
        table.filter(data.reorders, keeping: fn(_reorder, found) {
          found.status == inventory.Ordered
        }),
      )
    },
    initial: Waiting,
    on: fn(_ctx: tazuna.MachineContext(inventory.Data, tazuna.Id, Wait), _event) {
      tazuna.Stay
    },
    timers: tazuna.timers(
      due: fn(ctx: tazuna.TimerContext(inventory.Data, tazuna.Id, Wait)) {
        case ctx.state, table.get(ctx.data.reorders, ctx.key) {
          Waiting, Ok(found) ->
            option.Some(tazuna.Timer(at: found.expected_by, enter: Overdue))
          _, _ -> option.None
        }
      },
      lateness: tazuna.late_by_at_most(duration.hours(1)),
    ),
    entry: fn(ctx: tazuna.MachineContext(inventory.Data, tazuna.Id, Wait)) {
      case ctx.state, table.get(ctx.data.reorders, ctx.key) {
        Overdue, Ok(found) -> [
          tazuna.request_external_command(
            command: mailer.send(),
            payload: mailer.Mail(
              to: mailer.staff_inbox,
              about: mailer.ReorderOverdue(sku: found.sku),
            ),
            on_response: fn(_response) { [] },
          ),
        ]
        _, _ -> []
      }
    },
    invariants: [],
  )
}

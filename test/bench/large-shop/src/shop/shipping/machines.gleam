//// Shipping's machine: follows each parcel, and reports a dispatched parcel
//// lost when no delivery scan comes in time.

import gleam/option
import shop/shipping
import shop/shipping/commands
import shop/shipping/state
import tazuna
import tazuna/duration
import tazuna/table

pub type Phase {
  Labelling
  LabelRefused
  Labelled
  Packed
  Dispatched
  /// No delivery scan came in time.
  Overdue
  Delivered
  Lost
  Cancelled
}

pub fn parcel() -> tazuna.Machine(shipping.Data, state.Event) {
  tazuna.machine(
    instances: fn(data: shipping.Data) { table.keys(data.shipments) },
    initial: Labelling,
    on: fn(ctx: tazuna.MachineContext(shipping.Data, tazuna.Id, Phase), _event) {
      case table.get(ctx.data.shipments, ctx.key) {
        Ok(found) ->
          case phase_of(found.status) {
            phase if phase != ctx.state -> tazuna.Enter(phase)
            _ -> tazuna.Stay
          }
        Error(Nil) -> tazuna.Stay
      }
    },
    timers: tazuna.timers(
      due: fn(ctx: tazuna.TimerContext(shipping.Data, tazuna.Id, Phase)) {
        case ctx.state, table.get(ctx.data.shipments, ctx.key) {
          Dispatched, Ok(found) ->
            option.Some(tazuna.Timer(at: found.lost_by, enter: Overdue))
          _, _ -> option.None
        }
      },
      lateness: tazuna.late_by_at_most(lateness_bound()),
    ),
    entry: fn(ctx: tazuna.MachineContext(shipping.Data, tazuna.Id, Phase)) {
      case ctx.state {
        Overdue -> [
          tazuna.request_command(
            command: commands.report_lost(),
            payload: ctx.key,
            on_response: fn(_response) { [] },
          ),
        ]
        _ -> []
      }
    },
    invariants: [
      tazuna.rule(
        "the_phase_follows_the_shipment",
        fn(ctx: tazuna.MachineContext(shipping.Data, tazuna.Id, Phase)) {
          case table.get(ctx.data.shipments, ctx.key) {
            Ok(found) -> phase_of(found.status) == ctx.state
            Error(Nil) -> False
          }
        },
      ),
    ],
  )
}

fn phase_of(status: shipping.ShipmentStatus) -> Phase {
  case status {
    shipping.Labelling -> Labelling
    shipping.LabelRefused -> LabelRefused
    shipping.Labelled -> Labelled
    shipping.Packed -> Packed
    shipping.Dispatched -> Dispatched
    shipping.Delivered -> Delivered
    shipping.Lost -> Lost
    shipping.Cancelled -> Cancelled
  }
}

pub fn lateness_bound() -> duration.Duration {
  duration.hours(1)
}

//// Payments' machine: follows each payment that still needs the gateway or
//// the staff, voids a charge the gateway does not answer in time, and
//// concedes a dispute nobody answers in time.

import gleam/option
import shop/payments
import shop/payments/commands
import shop/payments/state
import tazuna
import tazuna/duration
import tazuna/table

pub type Phase {
  Charging
  Captured
  Refunding
  Refused
  Disputed
  Voiding
  /// The payment needs nothing more.
  Settled
  /// The gateway did not answer the charge in time.
  TimedOut
  /// Nobody answered the dispute in time.
  Unanswered
}

pub fn payment_flow() -> tazuna.Machine(payments.Data, state.Event) {
  tazuna.machine(
    instances: fn(data: payments.Data) { table.keys(data.payments) },
    initial: Charging,
    on: fn(ctx: tazuna.MachineContext(payments.Data, tazuna.Id, Phase), _event) {
      case table.get(ctx.data.payments, ctx.key) {
        Ok(found) ->
          case phase_of(found.status) {
            phase if phase != ctx.state -> tazuna.Enter(phase)
            _ -> tazuna.Stay
          }
        Error(Nil) -> tazuna.Stay
      }
    },
    timers: tazuna.timers(
      due: fn(ctx: tazuna.TimerContext(payments.Data, tazuna.Id, Phase)) {
        case ctx.state {
          Charging ->
            case table.get(ctx.data.payments, ctx.key) {
              Ok(found) ->
                option.Some(tazuna.Timer(at: found.answer_by, enter: TimedOut))
              Error(Nil) -> option.None
            }
          Disputed ->
            case table.get(ctx.data.disputes, ctx.key) {
              Ok(dispute) if dispute.status == payments.Open ->
                option.Some(tazuna.Timer(
                  at: dispute.respond_by,
                  enter: Unanswered,
                ))
              _ -> option.None
            }
          _ -> option.None
        }
      },
      lateness: tazuna.late_by_at_most(lateness_bound()),
    ),
    entry: fn(ctx: tazuna.MachineContext(payments.Data, tazuna.Id, Phase)) {
      case ctx.state {
        TimedOut -> [
          tazuna.request_command(
            command: commands.void_charge(),
            payload: ctx.key,
            on_response: fn(_response) { [] },
          ),
        ]
        Unanswered -> [
          tazuna.request_command(
            command: commands.expire_dispute(),
            payload: ctx.key,
            on_response: fn(_response) { [] },
          ),
        ]
        _ -> []
      }
    },
    invariants: [
      tazuna.rule(
        "the_phase_follows_the_payment",
        fn(ctx: tazuna.MachineContext(payments.Data, tazuna.Id, Phase)) {
          case table.get(ctx.data.payments, ctx.key) {
            Ok(found) -> phase_of(found.status) == ctx.state
            Error(Nil) -> False
          }
        },
      ),
    ],
  )
}

fn phase_of(status: payments.Status) -> Phase {
  case status {
    payments.Charging -> Charging
    payments.Captured(..) -> Captured
    payments.Refunding(..) -> Refunding
    payments.Refused(..) -> Refused
    payments.Disputed(..) -> Disputed
    payments.Voiding -> Voiding
    payments.Declined
    | payments.Voided
    | payments.Refunded
    | payments.ChargedBack -> Settled
  }
}

pub fn lateness_bound() -> duration.Duration {
  duration.minutes(1)
}

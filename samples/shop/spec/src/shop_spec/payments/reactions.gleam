//// Payments' reaction: the payment processing that talks to the gateway.

import shop_spec/orders/events as orders_events
import shop_spec/payment_gateway
import shop_spec/payments/commands
import shop_spec/payments/state.{type Event, type Records}
import tazuna.{type Effect, type Id, type Reaction, type ReactionContext}
import tazuna/table

/// Charges what orders asks for, and refunds the charge of a cancelled
/// order, whether the cancellation comes before or after the capture.
pub fn payment_processing() -> Reaction(Records, Event) {
  tazuna.reaction(
    name: "payment processing",
    react: fn(ctx: ReactionContext(Records), event) {
      case event {
        state.OrderNews(news: orders_events.PaymentRequested(order:, amount:)) -> [
          tazuna.send_command(
            command: commands.start_charge(),
            input: commands.PaymentRequest(order:, amount:),
            on_answer: fn(_answer) { [] },
          ),
        ]
        state.ChargeStarted(order:, amount:) -> [
          tazuna.request_command(
            command: payment_gateway.charge(),
            input: payment_gateway.Charge(order:, amount:),
            on_answer: fn(answer) {
              case answer {
                Ok(receipt) -> [
                  state.ChargeCaptured(order:, transaction: receipt.transaction),
                ]
                Error(_) -> [state.ChargeDeclined(order:)]
              }
            },
          ),
        ]
        state.RefundStarted(order:, transaction:, amount:) -> [
          tazuna.request_command(
            command: payment_gateway.refund(),
            input: payment_gateway.Refund(transaction:, amount:),
            on_answer: fn(answer) {
              case answer {
                Ok(Nil) -> [state.RefundCompleted(order:)]
                Error(_) -> [state.RefundRefused(order:)]
              }
            },
          ),
        ]
        state.ChargeCaptured(order:, ..) ->
          refund_if_cancelled(ctx.records, order)
        state.OrderNews(news: orders_events.OrderCancelled(order:)) ->
          refund_if_cancelled(ctx.records, order)
        _ -> []
      }
    },
  )
}

fn refund_if_cancelled(records: Records, order: Id) -> List(Effect(Event)) {
  case table.get(records.payments, order) {
    Ok(state.Payment(status: state.Captured(..), cancelled: True, ..)) -> [
      tazuna.send_command(
        command: commands.start_refund(),
        input: order,
        on_answer: fn(_answer) { [] },
      ),
    ]
    _ -> []
  }
}

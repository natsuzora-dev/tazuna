//// Payments' reaction: the payment processing that talks to the gateway.

import shop_spec/orders
import shop_spec/payment_gateway
import shop_spec/payments
import shop_spec/payments/commands
import shop_spec/payments/state
import tazuna
import tazuna/table

pub fn payment_processing() -> tazuna.Reaction(payments.Records, state.Event) {
  tazuna.reaction(
    name: "payment processing",
    react: fn(ctx: tazuna.ReactionContext(payments.Records), event) {
      case event {
        state.OrderNews(news: orders.PaymentDue(order:, amount:)) -> [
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
        state.OrderNews(news: orders.OrderWithdrawn(order:)) ->
          refund_if_cancelled(ctx.records, order)
        _ -> []
      }
    },
  )
}

fn refund_if_cancelled(
  records: payments.Records,
  order: tazuna.Id,
) -> List(tazuna.Effect(state.Event)) {
  case table.get(records.payments, order) {
    Ok(payments.Payment(status: payments.Captured(..), cancelled: True, ..)) -> [
      tazuna.send_command(
        command: commands.start_refund(),
        input: order,
        on_answer: fn(_answer) { [] },
      ),
    ]
    _ -> []
  }
}

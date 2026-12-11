//// Payments' reaction: the payment processing that talks to the gateway.

import shop_spec/orders
import shop_spec/payment_gateway
import shop_spec/payments
import shop_spec/payments/commands
import shop_spec/payments/state
import tazuna
import tazuna/table

pub fn payment_processing() -> tazuna.Reaction(payments.Data, state.Event) {
  tazuna.reaction(
    name: "payment processing",
    react: fn(ctx: tazuna.ReactionContext(payments.Data), event) {
      case event {
        state.OrderNews(news: orders.PaymentDue(order:, amount:)) -> [
          tazuna.request_command(
            command: commands.start_charge(),
            payload: commands.PaymentRequest(order:, amount:),
            on_response: fn(_response) { [] },
          ),
        ]
        state.ChargeStarted(order:, amount:) -> [
          tazuna.request_external_command(
            command: payment_gateway.charge(),
            payload: payment_gateway.Charge(order:, amount:),
            on_response: fn(response) {
              case response {
                Ok(receipt) -> [
                  state.ChargeCaptured(order:, transaction: receipt.transaction),
                ]
                Error(_) -> [state.ChargeDeclined(order:)]
              }
            },
          ),
        ]
        state.RefundStarted(order:, transaction:, amount:) -> [
          tazuna.request_external_command(
            command: payment_gateway.refund(),
            payload: payment_gateway.Refund(transaction:, amount:),
            on_response: fn(response) {
              case response {
                Ok(Nil) -> [state.RefundCompleted(order:)]
                Error(_) -> [state.RefundRefused(order:)]
              }
            },
          ),
        ]
        state.ChargeCaptured(order:, ..) -> refund_if_cancelled(ctx.data, order)
        state.OrderNews(news: orders.OrderWithdrawn(order:)) ->
          refund_if_cancelled(ctx.data, order)
        _ -> []
      }
    },
  )
}

fn refund_if_cancelled(
  data: payments.Data,
  order: tazuna.Id,
) -> List(tazuna.Request(state.Event)) {
  case table.get(data.payments, order) {
    Ok(payments.Payment(status: payments.Captured(..), cancelled: True, ..)) -> [
      tazuna.request_command(
        command: commands.start_refund(),
        payload: order,
        on_response: fn(_response) { [] },
      ),
    ]
    _ -> []
  }
}

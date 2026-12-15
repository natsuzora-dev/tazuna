//// Payments' reaction: the payment processing that talks to the gateway.

import shop/orders
import shop/payment_gateway
import shop/payments
import shop/payments/commands
import shop/payments/state
import tazuna
import tazuna/table

pub fn payment_processing() -> tazuna.Reaction(payments.Data, state.Event) {
  tazuna.reaction(react: fn(ctx: tazuna.ReactionContext(payments.Data), event) {
    case event {
      state.OrderNews(news: orders.PaymentDue(order:, amount:)) -> [
        tazuna.request_command(
          command: commands.start_charge(),
          payload: commands.PaymentRequest(order:, amount:),
          on_response: fn(_response) { [] },
        ),
      ]
      state.ChargeStarted(order:, amount:) -> [
        charge(order, amount, 1),
      ]
      state.ChargeRetried(order:, attempt:) ->
        case table.get(ctx.data.payments, order) {
          Ok(found) -> [charge(order, found.amount, attempt)]
          Error(Nil) -> []
        }
      state.VoidStarted(order:) ->
        case table.get(ctx.data.payments, order) {
          Ok(found) -> [
            tazuna.request_external_command(
              command: payment_gateway.void(),
              payload: payment_gateway.Void(order:, attempt: found.attempt),
              on_response: fn(response) {
                case response {
                  Ok(Nil) -> [state.ChargeVoided(order:)]
                  Error(_) -> []
                }
              },
            ),
          ]
          Error(Nil) -> []
        }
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
      state.EvidenceSubmitted(order:) ->
        case table.get(ctx.data.disputes, order) {
          Ok(dispute) -> [
            tazuna.request_external_command(
              command: payment_gateway.submit_evidence(),
              payload: payment_gateway.Evidence(
                transaction: dispute.transaction,
                order:,
              ),
              on_response: fn(response) {
                case response {
                  Ok(payment_gateway.Won) -> [state.DisputeWon(order:)]
                  Ok(payment_gateway.Lost) | Error(_) -> [
                    state.DisputeLost(order:),
                  ]
                }
              },
            ),
          ]
          Error(Nil) -> []
        }
      state.ChargeCaptured(order:, ..)
      | state.RefundCompleted(order:)
      | state.DisputeWon(order:) -> refund_if_cancelled(ctx.data, order)
      state.OrderNews(news: orders.OrderWithdrawn(order:)) ->
        case table.get(ctx.data.payments, order) {
          Ok(payments.Payment(status: payments.Charging, ..)) -> [
            tazuna.request_command(
              command: commands.void_charge(),
              payload: order,
              on_response: fn(_response) { [] },
            ),
          ]
          _ -> refund_if_cancelled(ctx.data, order)
        }
      state.AfterSaleNews(news: orders.RefundDue(order:, amount:)) -> [
        tazuna.request_command(
          command: commands.start_partial_refund(),
          payload: commands.PaymentRequest(order:, amount:),
          on_response: fn(_response) { [] },
        ),
      ]
      state.DisputeNews(news: payment_gateway.DisputeOpened(
        order:,
        transaction:,
      )) -> [
        tazuna.request_command(
          command: commands.open_dispute(),
          payload: commands.DisputeNotice(order:, transaction:),
          on_response: fn(_response) { [] },
        ),
      ]
      _ -> []
    }
  })
}

fn charge(
  order: tazuna.Id,
  amount: Int,
  attempt: Int,
) -> tazuna.Request(state.Event) {
  tazuna.request_external_command(
    command: payment_gateway.charge(),
    payload: payment_gateway.Charge(order:, amount:, attempt:),
    on_response: fn(response) {
      case response {
        Ok(receipt) -> [
          state.ChargeCaptured(order:, transaction: receipt.transaction),
        ]
        Error(_) -> [state.ChargeDeclined(order:)]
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

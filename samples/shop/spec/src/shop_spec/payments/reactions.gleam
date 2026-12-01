import gleam/option.{None, Some}
import shop_spec/events
import shop_spec/payment_gateway.{Charge, Refund}
import shop_spec/payments/commands.{Due}
import shop_spec/payments/state.{
  type Records, Captured, ChargeCaptured, ChargeDeclined, ChargeStarted,
  OrderNews, Payment, RefundDone, RefundFailed, RefundStarted,
}
import tazuna.{type Id, type ReactionContext}
import tazuna/table

/// Talks to the gateway: charges what orders asks for, and refunds the
/// charge of a cancelled order, whether the cancellation comes before or
/// after the capture.
pub fn gateway() -> tazuna.Reaction(Records, state.Event) {
  tazuna.reaction(
    name: "gateway",
    react: fn(ctx: ReactionContext(Records), event) {
      case event {
        OrderNews(events.PaymentDue(order, amount)) -> [
          tazuna.send_command(
            command: commands.start_charge(),
            input: Due(order, amount),
            on_answer: fn(_answer) { [] },
          ),
        ]
        ChargeStarted(order, amount) -> [
          tazuna.request_command(
            command: payment_gateway.charge(),
            input: Charge(order, amount),
            on_answer: fn(answer) {
              case answer {
                Ok(receipt) -> [ChargeCaptured(order, receipt.transaction)]
                Error(_) -> [ChargeDeclined(order)]
              }
            },
          ),
        ]
        RefundStarted(order, transaction) ->
          case table.get(ctx.records.payments, order) {
            Some(payment) -> [
              tazuna.request_command(
                command: payment_gateway.refund(),
                input: Refund(transaction, payment.amount),
                on_answer: fn(answer) {
                  case answer {
                    Ok(Nil) -> [RefundDone(order)]
                    Error(_) -> [RefundFailed(order)]
                  }
                },
              ),
            ]
            None -> []
          }
        ChargeCaptured(order, _) -> refund_if_cancelled(ctx.records, order)
        OrderNews(events.OrderCancelled(order)) ->
          refund_if_cancelled(ctx.records, order)
        _ -> []
      }
    },
  )
}

fn refund_if_cancelled(
  records: Records,
  order: Id,
) -> List(tazuna.Effect(state.Event)) {
  case table.get(records.payments, order) {
    Some(Payment(status: Captured(_), cancelled: True, ..)) -> [
      tazuna.send_command(
        command: commands.start_refund(),
        input: order,
        on_answer: fn(_answer) { [] },
      ),
    ]
    _ -> []
  }
}

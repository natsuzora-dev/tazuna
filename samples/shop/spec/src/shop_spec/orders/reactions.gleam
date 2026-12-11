//// Orders' reaction: the checkout that moves each order on.

import shop_spec/inventory
import shop_spec/mailer
import shop_spec/orders
import shop_spec/orders/commands
import shop_spec/orders/state
import shop_spec/payments
import tazuna
import tazuna/table

pub fn checkout() -> tazuna.Reaction(orders.Records, state.Event) {
  tazuna.reaction(
    name: "checkout",
    react: fn(ctx: tazuna.ReactionContext(orders.Records), event) {
      case event {
        state.StockNews(news: inventory.StockReserved(order:)) -> [
          tazuna.send_command(
            command: commands.request_payment(),
            input: order,
            on_answer: fn(_answer) { [] },
          ),
        ]
        state.StockNews(news: inventory.StockShort(order:)) -> [
          tazuna.send_command(
            command: commands.cancel_order_for_reason(),
            input: commands.Cancellation(order:, reason: orders.NoStock),
            on_answer: fn(_answer) { [] },
          ),
        ]
        state.PaymentNews(news: payments.PaymentTaken(order:)) -> [
          tazuna.send_command(
            command: commands.confirm_order(),
            input: order,
            on_answer: fn(_answer) { [] },
          ),
        ]
        state.PaymentNews(news: payments.PaymentFailed(order:)) -> [
          tazuna.send_command(
            command: commands.cancel_order_for_reason(),
            input: commands.Cancellation(order:, reason: orders.PaymentDeclined),
            on_answer: fn(_answer) { [] },
          ),
        ]
        state.OrderConfirmed(order:) ->
          mail_about(ctx.records, order, mailer.OrderConfirmation(order:))
        state.OrderCancelled(order:, ..) ->
          mail_about(ctx.records, order, mailer.OrderCancellation(order:))
        _ -> []
      }
    },
  )
}

fn mail_about(
  records: orders.Records,
  order: tazuna.Id,
  about: mailer.MailKind,
) -> List(tazuna.Effect(state.Event)) {
  case table.get(records.orders, order) {
    Ok(found) -> [
      tazuna.request_command(
        command: mailer.send(),
        input: mailer.Mail(to: found.email, about:),
        on_answer: fn(_answer) { [] },
      ),
    ]
    Error(Nil) -> []
  }
}

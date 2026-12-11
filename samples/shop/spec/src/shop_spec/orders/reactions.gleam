//// Orders' reaction: the checkout that moves each order on.

import shop_spec/inventory
import shop_spec/mailer
import shop_spec/orders
import shop_spec/orders/commands
import shop_spec/orders/state
import shop_spec/payments
import tazuna
import tazuna/table

pub fn checkout() -> tazuna.Reaction(orders.Data, state.Event) {
  tazuna.reaction(
    name: "checkout",
    react: fn(ctx: tazuna.ReactionContext(orders.Data), event) {
      case event {
        state.StockNews(news: inventory.StockReserved(order:)) -> [
          tazuna.request_command(
            command: commands.request_payment(),
            payload: order,
            on_response: fn(_response) { [] },
          ),
        ]
        state.StockNews(news: inventory.StockShort(order:)) -> [
          tazuna.request_command(
            command: commands.cancel_order_for_reason(),
            payload: commands.Cancellation(order:, reason: orders.NoStock),
            on_response: fn(_response) { [] },
          ),
        ]
        state.PaymentNews(news: payments.PaymentTaken(order:)) -> [
          tazuna.request_command(
            command: commands.confirm_order(),
            payload: order,
            on_response: fn(_response) { [] },
          ),
        ]
        state.PaymentNews(news: payments.PaymentFailed(order:)) -> [
          tazuna.request_command(
            command: commands.cancel_order_for_reason(),
            payload: commands.Cancellation(
              order:,
              reason: orders.PaymentDeclined,
            ),
            on_response: fn(_response) { [] },
          ),
        ]
        state.OrderConfirmed(order:) ->
          mail_about(ctx.data, order, mailer.OrderConfirmation(order:))
        state.OrderCancelled(order:, ..) ->
          mail_about(ctx.data, order, mailer.OrderCancellation(order:))
        _ -> []
      }
    },
  )
}

fn mail_about(
  data: orders.Data,
  order: tazuna.Id,
  about: mailer.MailKind,
) -> List(tazuna.Request(state.Event)) {
  case table.get(data.orders, order) {
    Ok(found) -> [
      tazuna.request_external_command(
        command: mailer.send(),
        payload: mailer.Mail(to: found.email, about:),
        on_response: fn(_response) { [] },
      ),
    ]
    Error(Nil) -> []
  }
}

//// Orders' reaction: the checkout that moves each order on.

import shop_spec/inventory/stock_events
import shop_spec/mailer.{type MailKind}
import shop_spec/orders/commands
import shop_spec/orders/state.{type Event, type Records}
import shop_spec/payments/payment_events
import tazuna.{type Effect, type Id, type Reaction, type ReactionContext}
import tazuna/table

pub fn checkout() -> Reaction(Records, Event) {
  tazuna.reaction(
    name: "checkout",
    react: fn(ctx: ReactionContext(Records), event) {
      case event {
        state.StockNews(news: stock_events.StockHeld(order:)) -> [
          tazuna.send_command(
            command: commands.request_payment(),
            input: order,
            on_answer: fn(_answer) { [] },
          ),
        ]
        state.StockNews(news: stock_events.StockHoldFailed(order:)) -> [
          tazuna.send_command(
            command: commands.cancel_order_for_reason(),
            input: commands.Cancellation(order:, reason: state.NoStock),
            on_answer: fn(_answer) { [] },
          ),
        ]
        state.PaymentNews(news: payment_events.ChargeCaptured(order:)) -> [
          tazuna.send_command(
            command: commands.confirm_order(),
            input: order,
            on_answer: fn(_answer) { [] },
          ),
        ]
        state.PaymentNews(news: payment_events.ChargeDeclined(order:)) -> [
          tazuna.send_command(
            command: commands.cancel_order_for_reason(),
            input: commands.Cancellation(order:, reason: state.PaymentDeclined),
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
  records: Records,
  order: Id,
  about: MailKind,
) -> List(Effect(Event)) {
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

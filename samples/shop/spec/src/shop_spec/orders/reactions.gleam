import gleam/option.{None, Some}
import shop_spec/events
import shop_spec/mailer.{Mail}
import shop_spec/orders/commands.{Cancellation}
import shop_spec/orders/state.{
  type Records, OrderCancelled, OrderConfirmed, OutOfStock, PaymentFailed,
  PaymentNews, StockNews,
}
import tazuna.{type Id}
import tazuna/table

/// Moves an order on when inventory or payments report, and mails the
/// customer when it is confirmed or cancelled.
pub fn checkout() -> tazuna.Reaction(Records, state.Event) {
  tazuna.reaction(name: "checkout", react: fn(ctx, event) {
    case event {
      StockNews(events.StockHeld(order)) -> [
        tazuna.send_command(
          command: commands.request_payment(),
          input: order,
          on_answer: fn(_answer) { [] },
        ),
      ]
      StockNews(events.OutOfStock(order)) -> [
        tazuna.send_command(
          command: commands.cancel_for_reason(),
          input: Cancellation(order: order, reason: OutOfStock),
          on_answer: fn(_answer) { [] },
        ),
      ]
      PaymentNews(events.PaymentCaptured(order)) -> [
        tazuna.send_command(
          command: commands.confirm(),
          input: order,
          on_answer: fn(_answer) { [] },
        ),
      ]
      PaymentNews(events.PaymentFailed(order)) -> [
        tazuna.send_command(
          command: commands.cancel_for_reason(),
          input: Cancellation(order: order, reason: PaymentFailed),
          on_answer: fn(_answer) { [] },
        ),
      ]
      OrderConfirmed(order) ->
        mail_about(ctx.records, order, "Your order is confirmed")
      OrderCancelled(order, _reason) ->
        mail_about(ctx.records, order, "Your order is cancelled")
      _ -> []
    }
  })
}

fn mail_about(
  records: Records,
  order: Id,
  subject: String,
) -> List(tazuna.Effect(state.Event)) {
  case table.get(records.orders, order) {
    Some(found) -> [
      tazuna.request_command(
        command: mailer.send(),
        input: Mail(to: found.email, subject: subject),
        on_answer: fn(_answer) { [] },
      ),
    ]
    None -> []
  }
}

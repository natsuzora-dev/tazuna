import gleam/option.{None, Some}
import shop_spec/events
import shop_spec/mailer.{
  type MailKind, Mail, OrderCancellation, OrderConfirmation,
}
import shop_spec/orders/commands.{Cancellation}
import shop_spec/orders/state.{
  type Records, NoStock, Paid, PaymentNews, PaymentRefused, StockNews, Voided,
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
          input: Cancellation(order: order, reason: NoStock),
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
          input: Cancellation(order: order, reason: PaymentRefused),
          on_answer: fn(_answer) { [] },
        ),
      ]
      Paid(order) -> mail_about(ctx.records, order, OrderConfirmation(order))
      Voided(order, _reason) ->
        mail_about(ctx.records, order, OrderCancellation(order))
      _ -> []
    }
  })
}

fn mail_about(
  records: Records,
  order: Id,
  about: MailKind,
) -> List(tazuna.Effect(state.Event)) {
  case table.get(records.orders, order) {
    Ok(found) -> [
      tazuna.request_command(
        command: mailer.send(),
        input: Mail(to: found.email, about: about),
        on_answer: fn(_answer) { [] },
      ),
    ]
    Error(Nil) -> []
  }
}

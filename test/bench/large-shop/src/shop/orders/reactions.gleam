//// Orders' reactions: the checkout that moves each order on as the other
//// services report back, the tax quotes a checkout waits for, and the mail
//// that keeps the customer informed.

import gleam/option
import shop/inventory
import shop/mailer
import shop/orders
import shop/orders/commands
import shop/orders/state
import shop/payments
import shop/shipping
import shop/tax_service
import tazuna
import tazuna/table

pub fn checkout() -> tazuna.Reaction(orders.Data, state.Event) {
  tazuna.reaction(react: fn(_ctx: tazuna.ReactionContext(orders.Data), event) {
    case event {
      state.StockNews(news: inventory.StockReserved(order:)) -> [
        own(commands.request_payment(), order),
      ]
      state.StockNews(news: inventory.StockShort(order:)) -> [
        own(
          commands.cancel_order_for_reason(),
          commands.Cancellation(order:, reason: orders.NoStock),
        ),
      ]
      state.PaymentNews(news: payments.PaymentTaken(order:)) -> [
        own(commands.confirm_order(), order),
      ]
      state.PaymentNews(news: payments.PaymentFailed(order:)) -> [
        own(
          commands.cancel_order_for_reason(),
          commands.Cancellation(order:, reason: orders.PaymentDeclined),
        ),
      ]
      state.ShipmentNews(news: shipping.ShipmentDispatched(order:, tracking:)) -> [
        own(commands.mark_shipped(), commands.Dispatch(order:, tracking:)),
      ]
      state.ShipmentNews(news: shipping.ShipmentDelivered(order:)) -> [
        own(commands.mark_delivered(), order),
      ]
      state.ReturnParcelNews(news: shipping.ReturnReceived(order:, ..)) -> [
        own(commands.receive_return(), order),
      ]
      state.RefundNews(news: payments.RefundFailed(order:, amount:)) -> [
        own(commands.record_refund_failure(), commands.Refund(order:, amount:)),
      ]
      _ -> []
    }
  })
}

fn own(
  command: tazuna.OwnCommand(
    orders.Data,
    state.Event,
    payload,
    commands.Rejection,
  ),
  payload: payload,
) -> tazuna.Request(state.Event) {
  tazuna.request_command(command:, payload:, on_response: fn(_response) { [] })
}

/// Asks the tax service to quote a checkout with a shipping address each
/// time what it pays tax on changes.
pub fn tax_quoting() -> tazuna.Reaction(orders.Data, state.Event) {
  tazuna.reaction(react: fn(ctx: tazuna.ReactionContext(orders.Data), event) {
    case event {
      state.LineAdded(order:, ..)
      | state.LineRemoved(order:, ..)
      | state.QuantityChanged(order:, ..)
      | state.CouponApplied(order:, ..)
      | state.CouponRemoved(order:)
      | state.ShippingAddressSet(order:, ..)
      | state.ShippingMethodChosen(order:, ..) ->
        case table.get(ctx.data.orders, order) {
          Ok(
            orders.Order(
              status: orders.Draft,
              shipping_address: option.Some(address),
              ..,
            ) as found,
          ) -> {
            let goods = found.subtotal - found.discount
            let shipping = found.shipping_fee
            [
              tazuna.request_external_query(
                query: tax_service.quote(),
                payload: tax_service.TaxRequest(
                  country: address.country,
                  goods:,
                  shipping:,
                ),
                on_response: fn(quote) {
                  [state.TaxQuoted(order:, goods:, shipping:, tax: quote.tax)]
                },
              ),
            ]
          }
          _ -> []
        }
      _ -> []
    }
  })
}

pub fn customer_mail() -> tazuna.Reaction(orders.Data, state.Event) {
  tazuna.reaction(react: fn(ctx: tazuna.ReactionContext(orders.Data), event) {
    case event {
      state.OrderConfirmed(order:) | state.ConfirmationResent(order:) ->
        mail_about(ctx.data, order, mailer.OrderConfirmation(order:))
      state.OrderCancelled(order:, ..) ->
        mail_about(ctx.data, order, mailer.OrderCancellation(order:))
      state.OrderShipped(order:, tracking:) ->
        mail_about(ctx.data, order, mailer.OrderDispatched(order:, tracking:))
      state.OrderDelivered(order:) ->
        mail_about(ctx.data, order, mailer.OrderDelivered(order:))
      state.ReturnAccepted(order:) ->
        mail_about(ctx.data, order, mailer.ReturnAccepted(order:))
      state.RefundNews(news: payments.RefundIssued(order:, amount:)) ->
        mail_about(ctx.data, order, mailer.RefundSent(order:, amount:))
      _ -> []
    }
  })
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

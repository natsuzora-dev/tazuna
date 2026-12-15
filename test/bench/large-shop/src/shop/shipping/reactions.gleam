//// Shipping's reaction: opens and cancels shipments as orders move on, buys
//// labels from the carrier, and follows the carrier's scans.

import shop/carrier
import shop/mailer
import shop/orders
import shop/shipping
import shop/shipping/commands
import shop/shipping/state
import tazuna
import tazuna/table

pub fn fulfilment() -> tazuna.Reaction(shipping.Data, state.Event) {
  tazuna.reaction(react: fn(ctx: tazuna.ReactionContext(shipping.Data), event) {
    case event {
      state.OrderNews(news: orders.ShipmentDue(
        order:,
        address:,
        method:,
        lines:,
      )) -> [
        tazuna.request_command(
          command: commands.create_shipment(),
          payload: commands.NewShipment(order:, address:, method:, lines:),
          on_response: fn(_response) { [] },
        ),
      ]
      state.OrderNews(news: orders.OrderWithdrawn(order:)) ->
        case table.get(ctx.data.shipments, order) {
          Ok(_) -> [
            tazuna.request_command(
              command: commands.cancel_shipment(),
              payload: order,
              on_response: fn(_response) { [] },
            ),
          ]
          Error(Nil) -> []
        }
      state.AfterSaleNews(news: orders.ReturnApproved(order:, from:)) -> [
        tazuna.request_command(
          command: commands.start_return(),
          payload: commands.ReturnStart(order:, from:),
          on_response: fn(_response) { [] },
        ),
      ]
      state.TrackingNews(news: carrier.ParcelDelivered(order:, tracking:)) -> [
        tazuna.request_command(
          command: commands.confirm_delivery(),
          payload: commands.TrackingNotice(order:, tracking:),
          on_response: fn(_response) { [] },
        ),
      ]
      state.TrackingNews(news: carrier.ParcelLost(order:, ..)) -> [
        tazuna.request_command(
          command: commands.report_lost(),
          payload: order,
          on_response: fn(_response) { [] },
        ),
      ]
      state.TrackingNews(news: carrier.ReturnParcelArrived(order:, tracking:)) -> [
        tazuna.request_command(
          command: commands.check_in_return(),
          payload: commands.TrackingNotice(order:, tracking:),
          on_response: fn(_response) { [] },
        ),
      ]
      state.ShipmentCreated(order:, ..)
      | state.LabelRetried(order:)
      | state.AddressCorrected(order:, ..)
      | state.ShipmentReshipped(order:) -> buy_label(ctx.data, order)
      state.ReturnLabelRequested(order:, from:) -> [
        tazuna.request_external_command(
          command: carrier.create_return_label(),
          payload: carrier.ReturnLabelRequest(order:, from:),
          on_response: fn(response) {
            case response {
              Ok(label) -> [
                state.ReturnLabelSent(order:, tracking: label.tracking),
              ]
              Error(_) -> []
            }
          },
        ),
      ]
      state.ParcelReportedLost(order:) -> [
        tazuna.request_external_command(
          command: mailer.send(),
          payload: mailer.Mail(
            to: mailer.staff_inbox,
            about: mailer.ParcelOverdue(order:),
          ),
          on_response: fn(_response) { [] },
        ),
      ]
      _ -> []
    }
  })
}

fn buy_label(
  data: shipping.Data,
  order: tazuna.Id,
) -> List(tazuna.Request(state.Event)) {
  case table.get(data.shipments, order) {
    Ok(shipment) -> [
      tazuna.request_external_command(
        command: carrier.create_label(),
        payload: carrier.LabelRequest(
          order:,
          address: shipment.address,
          method: shipment.method,
          lines: shipment.lines,
        ),
        on_response: fn(response) {
          case response {
            Ok(label) -> [state.LabelBought(order:, tracking: label.tracking)]
            Error(_) -> [state.LabelFailed(order:)]
          }
        },
      ),
    ]
    Error(Nil) -> []
  }
}

//// Inventory's reaction: holds, releases and sells stock as orders move on,
//// takes returns back, and reorders a SKU that runs low.

import shop/catalog
import shop/inventory
import shop/inventory/commands
import shop/inventory/state
import shop/orders
import shop/shipping
import tazuna
import tazuna/table

pub fn stock_keeping() -> tazuna.Reaction(inventory.Data, state.Event) {
  tazuna.reaction(react: fn(ctx: tazuna.ReactionContext(inventory.Data), event) {
    case event {
      state.OrderNews(news: orders.OrderOpened(order:, lines:)) -> [
        tazuna.request_command(
          command: commands.hold_stock(),
          payload: commands.Hold(order:, lines:),
          on_response: fn(_response) { [] },
        ),
      ]
      state.OrderNews(news: orders.OrderWithdrawn(order:)) ->
        case table.get(ctx.data.holds, order) {
          Ok(_) -> [
            tazuna.request_command(
              command: commands.release_hold(),
              payload: order,
              on_response: fn(_response) { [] },
            ),
          ]
          Error(Nil) -> []
        }
      state.OrderNews(news: orders.OrderPaid(order:)) ->
        case table.get(ctx.data.holds, order) {
          Ok(_) -> [
            tazuna.request_command(
              command: commands.sell_held_stock(),
              payload: order,
              on_response: fn(_response) { [] },
            ),
          ]
          Error(Nil) -> []
        }
      state.ReturnNews(news: shipping.ReturnReceived(order:, lines:)) -> [
        tazuna.request_command(
          command: commands.restock_returned(),
          payload: commands.Hold(order:, lines:),
          on_response: fn(_response) { [] },
        ),
      ]
      state.ProductNews(news: catalog.ProductArchived(sku:)) ->
        case table.get(ctx.data.stock, sku) {
          Ok(item) if !item.discontinued -> [
            tazuna.request_command(
              command: commands.discontinue_sku(),
              payload: sku,
              on_response: fn(_response) { [] },
            ),
          ]
          _ -> []
        }
      state.DamageWrittenOff(sku:, ..) -> reorder_if_low(ctx.data, sku)
      state.StockCounted(sku:, ..) -> reorder_if_low(ctx.data, sku)
      _ -> []
    }
  })
}

fn reorder_if_low(
  data: inventory.Data,
  sku: String,
) -> List(tazuna.Request(state.Event)) {
  case table.get(data.stock, sku) {
    Ok(item) if item.on_hand <= item.reorder_point && item.reorder_units > 0 -> [
      tazuna.request_command(
        command: commands.auto_reorder(),
        payload: sku,
        on_response: fn(_response) { [] },
      ),
    ]
    _ -> []
  }
}

//// Inventory's reaction: the stock holding that answers each placed order.

import shop_spec/inventory
import shop_spec/inventory/commands
import shop_spec/inventory/state
import shop_spec/orders
import tazuna

pub fn stock_holding() -> tazuna.Reaction(inventory.Data, state.Event) {
  tazuna.reaction(
    name: "stock_holding",
    react: fn(_ctx: tazuna.ReactionContext(inventory.Data), event) {
      case event {
        state.OrderNews(news: orders.OrderOpened(order:, lines:)) -> [
          tazuna.request_command(
            command: commands.hold_stock(),
            payload: commands.Hold(order:, lines:),
            on_response: fn(_response) { [] },
          ),
        ]
        _ -> []
      }
    },
  )
}

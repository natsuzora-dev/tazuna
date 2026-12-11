//// Inventory's reaction: the stock holding that answers each placed order.

import shop_spec/inventory
import shop_spec/inventory/commands
import shop_spec/inventory/state
import shop_spec/orders
import tazuna

pub fn stock_holding() -> tazuna.Reaction(inventory.Records, state.Event) {
  tazuna.reaction(
    name: "stock holding",
    react: fn(_ctx: tazuna.ReactionContext(inventory.Records), event) {
      case event {
        state.OrderNews(news: orders.OrderOpened(order:, lines:)) -> [
          tazuna.send_command(
            command: commands.hold_stock(),
            input: commands.Hold(order:, lines:),
            on_answer: fn(_answer) { [] },
          ),
        ]
        _ -> []
      }
    },
  )
}

//// Inventory's reaction: the stock holding that answers each placed order.

import shop_spec/inventory/commands
import shop_spec/inventory/state.{type Event, type Records}
import shop_spec/orders/events as orders_events
import tazuna.{type Reaction, type ReactionContext}

/// Tries to hold the lines of each order placed.
pub fn stock_holding() -> Reaction(Records, Event) {
  tazuna.reaction(
    name: "stock holding",
    react: fn(_ctx: ReactionContext(Records), event) {
      case event {
        state.OrderNews(news: orders_events.OrderPlaced(order:, lines:)) -> [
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

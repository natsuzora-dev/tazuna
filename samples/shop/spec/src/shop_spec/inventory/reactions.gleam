import shop_spec/events
import shop_spec/inventory/commands.{Hold}
import shop_spec/inventory/state.{type Records, OrderNews}
import tazuna

/// Tries to hold the lines of each order placed.
pub fn holding() -> tazuna.Reaction(Records, state.Event) {
  tazuna.reaction(name: "holding", react: fn(_ctx, event) {
    case event {
      OrderNews(events.OrderPlaced(order, lines)) -> [
        tazuna.send_command(
          command: commands.hold(),
          input: Hold(order, lines),
          on_answer: fn(_answer) { [] },
        ),
      ]
      _ -> []
    }
  })
}

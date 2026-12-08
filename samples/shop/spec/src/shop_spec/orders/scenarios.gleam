//// Orders' scenarios, compared with the snapshots in snapshots/orders/.

import shop_spec/caller.{type Caller}
import shop_spec/inventory/state as inventory_state
import shop_spec/inventory/stock_events
import shop_spec/mailer
import shop_spec/orders/commands
import shop_spec/orders/machines
import shop_spec/orders/order_events
import shop_spec/orders/queries
import shop_spec/orders/reactions
import shop_spec/orders/state.{type Event, type Records}
import shop_spec/payments/payment_events
import shop_spec/payments/state as payments_state
import tazuna.{type Scenario}
import tazuna/bag
import tazuna/duration

pub fn a_paid_order_is_confirmed() -> Scenario(Records, Event, Caller) {
  tazuna.scenario(name: "a paid order is confirmed", steps: [
    tazuna.step_command(
      command: commands.set_price(),
      caller: caller.Staff,
      input: commands.NewPrice(sku: "MUG", price: 1200),
    ),
    {
      use placed <- tazuna.step_command_then(
        command: commands.place_order(),
        caller: caller.Customer,
        input: commands.NewOrder(
          email: "ann@example.com",
          lines: bag.from_list([order_events.Line(sku: "MUG", quantity: 2)]),
        ),
      )
      let order = commands.new_order(placed)
      [
        tazuna.step_event(
          source: inventory_state.stock_events(),
          value: stock_events.StockHeld(order:),
        ),
        tazuna.step_event(
          source: payments_state.payment_events(),
          value: payment_events.ChargeCaptured(order:),
        ),
        tazuna.step_query(
          query: queries.order_status(),
          caller: caller.Customer,
          input: order,
        ),
        tazuna.step_answer_command(
          command: mailer.send(),
          requester: tazuna.from_reaction(reaction: reactions.checkout()),
          with: Ok(Nil),
        ),
      ]
    },
  ])
}

pub fn an_unpaid_order_is_cancelled() -> Scenario(Records, Event, Caller) {
  tazuna.scenario(name: "an unpaid order is cancelled", steps: [
    tazuna.step_command(
      command: commands.set_price(),
      caller: caller.Staff,
      input: commands.NewPrice(sku: "MUG", price: 1200),
    ),
    {
      use placed <- tazuna.step_command_then(
        command: commands.place_order(),
        caller: caller.Customer,
        input: commands.NewOrder(
          email: "ann@example.com",
          lines: bag.from_list([order_events.Line(sku: "MUG", quantity: 1)]),
        ),
      )
      let order = commands.new_order(placed)
      [
        tazuna.step_event(
          source: inventory_state.stock_events(),
          value: stock_events.StockHeld(order:),
        ),
        tazuna.step_wait(for: duration.minutes(14)),
        tazuna.step_query(
          query: queries.order_status(),
          caller: caller.Customer,
          input: order,
        ),
        tazuna.step_wait(for: duration.minutes(1)),
        tazuna.step_timer(machine: machines.payment_deadline(), key: order),
        tazuna.step_query(
          query: queries.order_status(),
          caller: caller.Customer,
          input: order,
        ),
      ]
    },
  ])
}

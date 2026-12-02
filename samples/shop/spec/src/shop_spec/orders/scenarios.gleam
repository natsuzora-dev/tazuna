import shop_spec/caller.{type Caller, Customer, Staff}
import shop_spec/events
import shop_spec/mailer
import shop_spec/orders/commands.{NewOrder, NewPrice}
import shop_spec/orders/machines
import shop_spec/orders/reactions
import shop_spec/orders/state.{type Records}
import tazuna
import tazuna/bag
import tazuna/duration

pub fn a_paid_order_is_confirmed() -> tazuna.Scenario(
  Records,
  state.Event,
  Caller,
) {
  tazuna.scenario(name: "a paid order is confirmed", steps: [
    tazuna.step_command(
      command: commands.set_price(),
      caller: Staff,
      input: NewPrice(sku: "MUG", price: 1200),
    ),
    {
      use placed <- tazuna.step_command_then(
        command: commands.place_order(),
        caller: Customer,
        input: NewOrder(
          email: "ann@example.com",
          lines: bag.from_list([events.Line(sku: "MUG", quantity: 2)]),
        ),
      )
      let order = tazuna.fresh(placed, "order")
      [
        tazuna.step_event(
          source: events.stock_events(),
          value: events.StockHeld(order),
        ),
        tazuna.step_event(
          source: events.payment_events(),
          value: events.PaymentCaptured(order),
        ),
        tazuna.step_query(
          query: commands.order_status(),
          caller: Customer,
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

pub fn an_unpaid_order_is_cancelled() -> tazuna.Scenario(
  Records,
  state.Event,
  Caller,
) {
  tazuna.scenario(name: "an unpaid order is cancelled", steps: [
    tazuna.step_command(
      command: commands.set_price(),
      caller: Staff,
      input: NewPrice(sku: "MUG", price: 1200),
    ),
    {
      use placed <- tazuna.step_command_then(
        command: commands.place_order(),
        caller: Customer,
        input: NewOrder(
          email: "ann@example.com",
          lines: bag.from_list([events.Line(sku: "MUG", quantity: 1)]),
        ),
      )
      let order = tazuna.fresh(placed, "order")
      [
        tazuna.step_event(
          source: events.stock_events(),
          value: events.StockHeld(order),
        ),
        tazuna.step_wait(for: duration.minutes(14)),
        tazuna.step_query(
          query: commands.order_status(),
          caller: Customer,
          input: order,
        ),
        tazuna.step_wait(for: duration.minutes(1)),
        tazuna.step_timer(machine: machines.payment_deadline(), key: order),
        tazuna.step_query(
          query: commands.order_status(),
          caller: Customer,
          input: order,
        ),
      ]
    },
  ])
}

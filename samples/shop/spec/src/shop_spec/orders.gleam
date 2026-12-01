//// Orders: staff set prices, and customers place and cancel orders.
////
//// An order waits for inventory to hold its stock, then for payments to
//// capture its total. Fifteen minutes after it is placed, an order that is
//// still waiting is cancelled. The customer gets a mail when the order is
//// confirmed or cancelled.

import shop_spec/events
import shop_spec/orders/commands
import shop_spec/orders/machines
import shop_spec/orders/reactions
import shop_spec/orders/responses
import shop_spec/orders/scenarios
import shop_spec/orders/state.{type Records, PaymentNews, Records, StockNews}
import tazuna
import tazuna/table

pub fn service() -> tazuna.Service(Records) {
  tazuna.service(
    name: "orders",
    init: Records(orders: table.new(), prices: table.new()),
    apply: state.apply,
    subscribes: [
      tazuna.subscribe(to: events.stock_events(), wrap: StockNews),
      tazuna.subscribe(to: events.payment_events(), wrap: PaymentNews),
    ],
    declares: [
      tazuna.declare_command(commands.set_price()),
      tazuna.declare_command(commands.place_order()),
      tazuna.declare_command(commands.cancel_order()),
      tazuna.declare_command(commands.request_payment()),
      tazuna.declare_command(commands.confirm()),
      tazuna.declare_command(commands.cancel_for_reason()),
      tazuna.declare_query(commands.order_status()),
      tazuna.declare_source(events.order_events()),
    ],
    machines: [tazuna.erase_machine(machines.payment_deadline())],
    reactions: [reactions.checkout()],
    invariants: state.invariants,
    responses: [
      responses.a_placed_order_is_confirmed_or_cancelled_in_time(),
    ],
    cascade: 1,
    scenarios: [
      scenarios.a_paid_order_is_confirmed(),
      scenarios.an_unpaid_order_is_cancelled(),
    ],
  )
}

pub fn scope() -> tazuna.Scope {
  tazuna.scope(
    service: service(),
    tables: [
      tazuna.table_bound(
        table: fn(records: Records) { records.orders },
        at_most: 3,
      ),
      tazuna.table_bound(
        table: fn(records: Records) { records.prices },
        at_most: 2,
      ),
    ],
    others_at_most: 2,
    steps: 3,
    explore_depth: 6,
    explore_states: 20_000,
    waits: [],
    values: [
      tazuna.values(of: tazuna.declare_command(commands.set_price()), try: [
        tazuna.ints([0, 1]),
        tazuna.strings(["", "MUG"]),
      ]),
      tazuna.values(of: tazuna.declare_command(commands.place_order()), try: [
        tazuna.ints([0, 1, 10, 11]),
        tazuna.strings(["MUG"]),
      ]),
      tazuna.values(of: tazuna.declare_command(commands.cancel_order()), try: [
        tazuna.outside_ids(1),
      ]),
      tazuna.values(of: tazuna.declare_query(commands.order_status()), try: [
        tazuna.outside_ids(1),
      ]),
      tazuna.values(of: tazuna.declare_source(events.stock_events()), try: [
        tazuna.outside_ids(1),
      ]),
      tazuna.values(of: tazuna.declare_source(events.payment_events()), try: [
        tazuna.outside_ids(1),
      ]),
    ],
  )
}

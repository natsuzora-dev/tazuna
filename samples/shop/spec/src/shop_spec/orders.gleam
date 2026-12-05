//// Orders: staff set prices, and customers place and cancel orders.
////
//// An order waits for inventory to hold its stock, then for payments to
//// capture its total. Fifteen minutes after it is placed, an order that is
//// still waiting is cancelled. The customer gets a mail when the order is
//// confirmed or cancelled.

import shop_spec/inventory/events as inventory_events
import shop_spec/orders/commands
import shop_spec/orders/events as orders_events
import shop_spec/orders/machines
import shop_spec/orders/queries
import shop_spec/orders/reactions
import shop_spec/orders/responses
import shop_spec/orders/scenarios
import shop_spec/orders/state.{type Records}
import shop_spec/payments/events as payments_events
import tazuna.{type Scope, type Service}
import tazuna/table

pub fn service() -> Service(Records) {
  tazuna.service(
    name: "orders",
    initial: state.Records(orders: table.new(), prices: table.new()),
    apply: state.apply,
    declarations: [
      tazuna.declare_command(commands.set_price()),
      tazuna.declare_command(commands.place_order()),
      tazuna.declare_command(commands.cancel_order()),
      tazuna.declare_command(commands.request_payment()),
      tazuna.declare_command(commands.confirm_order()),
      tazuna.declare_command(commands.cancel_order_for_reason()),
      tazuna.declare_query(queries.order_status()),
      tazuna.declare_source(orders_events.order_events()),
    ],
    subscriptions: [
      tazuna.subscribe(
        to: inventory_events.stock_events(),
        wrap: state.StockNews,
      ),
      tazuna.subscribe(
        to: payments_events.payment_events(),
        wrap: state.PaymentNews,
      ),
    ],
    machines: [tazuna.any_machine(machines.payment_deadline())],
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

pub fn scope() -> Scope {
  tazuna.scope(
    service: service(),
    bounds: tazuna.bounds(at_most: 2, except: [
      tazuna.bound(
        of: tazuna.table_field(fn(records: Records) { records.orders }),
        at_most: 3,
      ),
      tazuna.bound(
        of: tazuna.table_field(fn(records: Records) { records.prices }),
        at_most: 2,
      ),
    ]),
    explore: tazuna.explore(
      depth: 6,
      states: 20_000,
      items_at_most: 2,
      waits: [],
      values: [
        tazuna.values(of: tazuna.command_input(commands.set_price()), try: [
          tazuna.strings(["MUG"]),
        ]),
        tazuna.values(of: tazuna.command_input(commands.place_order()), try: [
          tazuna.strings(["MUG"]),
        ]),
        tazuna.values(of: tazuna.command_input(commands.cancel_order()), try: [
          tazuna.outside_ids(1),
        ]),
        tazuna.values(of: tazuna.query_input(queries.order_status()), try: [
          tazuna.outside_ids(1),
        ]),
        tazuna.values(
          of: tazuna.source_input(inventory_events.stock_events()),
          try: [
            tazuna.outside_ids(1),
          ],
        ),
        tazuna.values(
          of: tazuna.source_input(payments_events.payment_events()),
          try: [
            tazuna.outside_ids(1),
          ],
        ),
      ],
    ),
    search: tazuna.search(steps: 3),
  )
}

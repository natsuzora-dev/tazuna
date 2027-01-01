//// Inventory: staff and the warehouse keep the stock of each product, and
//// inventory holds stock for orders and reorders from suppliers.

import gleam/option.{type Option, None, Some}
import shop/catalog.{type ProductEvent, ProductArchived}
import shop/inventory.{
  type StockEvent, BackInStock, OutOfStock, StockReserved, StockShort,
}
import shop/inventory/commands.{nothing_more, with_shelves}
import shop/inventory/queries
import shop/inventory/state.{
  type Data, type Event, type Reorder, Data, HoldReleased, HoldSold, Ordered,
  ReorderFellOverdue, ReturnRestocked, ShelvesEmptied, ShelvesFilled,
  SkuDiscontinued, StockHeld, StockHoldFailed, on_hand, wanted,
}
import shop/mailer.{Mail, ReorderOverdue}
import shop/orders.{type OrderEvent, OrderOpened, OrderPaid, OrderWithdrawn}
import shop/shared.{type Line}
import shop/shipping.{type ReturnParcelEvent}
import tazuna.{
  type Id, type Input, type Output, type Row, type Service, AtMost, NoLimit,
}
import tazuna/bag.{type Bag}
import tazuna/duration
import tazuna/instant.{type Instant}
import tazuna/table

pub fn service() -> Service {
  tazuna.service(
    "inventory",
    start: Data(stock: table.new(), holds: table.new(), reorders: table.new()),
    apply: state.apply,
    inputs: [
      commands.restock_product(),
      commands.count_stock(),
      commands.write_off_damaged(),
      commands.set_reorder_policy(),
      commands.assign_bin(),
      commands.place_reorder(),
      commands.receive_reorder(),
      commands.cancel_reorder(),
      queries.stock_level(),
      queries.stock_item(),
      queries.held_units(),
      queries.open_reorders(),
      hear_order(),
      hear_product(),
      hear_return(),
      reorder_is_late(),
    ],
    outputs: [tell_stock(), tell_availability(), mail_staff()],
    always: [
      state.no_stock_level_is_negative(),
      state.no_damage_count_is_negative(),
      state.no_sold_count_is_negative(),
      state.no_reorder_policy_is_negative(),
      state.every_held_sku_has_a_stock_level(),
      state.every_held_quantity_is_positive(),
      state.every_reorder_is_for_a_known_sku(),
      state.every_reorder_orders_units(),
      state.only_a_received_reorder_has_received_units(),
    ],
    deadlines: [],
    own_deadlines: [],
  )
}

/// Holds stock for a new order, puts it back when the order is withdrawn,
/// and counts it as sold when the order is paid.
fn hear_order() -> Input(Data, Event) {
  tazuna.on_message(
    from: orders.order_events(),
    late_by: NoLimit,
    events: fn(data: Data, news: OrderEvent, _step) {
      case news {
        OrderOpened(order:, lines:) -> hold(data, order, lines)
        OrderWithdrawn(order:) ->
          case table.get(data.holds, order) {
            Ok(lines) ->
              with_shelves(data, HoldReleased(order:, lines:), nothing_more)
            Error(Nil) -> []
          }
        OrderPaid(order:) ->
          case table.get(data.holds, order) {
            Ok(lines) -> [HoldSold(order:, lines:)]
            Error(Nil) -> []
          }
        _ -> []
      }
    },
  )
}

fn hold(data: Data, order: Id, lines: Bag(Line)) -> List(Event) {
  let is_new = table.get(data.holds, order) == Error(Nil)
  let enough =
    bag.all(lines, satisfying: fn(line) {
      wanted(lines, line.sku) <= on_hand(data, line.sku)
    })
  case is_new && are_positive(lines), enough {
    True, True -> with_shelves(data, StockHeld(order:, lines:), nothing_more)
    True, False -> [StockHoldFailed(order:)]
    False, _ -> []
  }
}

fn are_positive(lines: Bag(Line)) -> Bool {
  bag.all(lines, satisfying: fn(line) { line.quantity > 0 })
}

fn hear_product() -> Input(Data, Event) {
  tazuna.on_message(
    from: catalog.product_events(),
    late_by: NoLimit,
    events: fn(data: Data, news: ProductEvent, _step) {
      case news {
        ProductArchived(sku:) ->
          case table.get(data.stock, sku) {
            Ok(item) if !item.discontinued -> [SkuDiscontinued(sku:)]
            _ -> []
          }
        _ -> []
      }
    },
  )
}

/// Puts returned lines back on the shelf.
fn hear_return() -> Input(Data, Event) {
  tazuna.on_message(
    from: shipping.return_parcel_events(),
    late_by: NoLimit,
    events: fn(data: Data, news: ReturnParcelEvent, _step) {
      case are_positive(news.lines) {
        True -> {
          let back = ReturnRestocked(order: news.order, lines: news.lines)
          with_shelves(data, back, nothing_more)
        }
        False -> []
      }
    },
  )
}

fn reorder_is_late() -> Input(Data, Event) {
  tazuna.on_timer(
    rows: fn(data: Data) { data.reorders },
    due: fn(reorder: Reorder) -> Option(Instant) {
      case reorder.status == Ordered && !reorder.overdue {
        True -> Some(reorder.expected_by)
        False -> None
      }
    },
    late_by: AtMost(duration.hours(1)),
    events: fn(_data, row: Row(Id, Reorder), _step) {
      [ReorderFellOverdue(reorder: row.key, sku: row.value.sku)]
    },
  )
}

fn tell_stock() -> Output(Data, Event) {
  tazuna.send(
    to: inventory.stock_events(),
    messages: fn(event) -> Bag(StockEvent) {
      bag.from_list(case event {
        StockHeld(order:, ..) -> [StockReserved(order:)]
        StockHoldFailed(order:) -> [StockShort(order:)]
        _ -> []
      })
    },
    promises: [],
  )
}

fn tell_availability() -> Output(Data, Event) {
  tazuna.send(
    to: inventory.availability_events(),
    messages: fn(event) {
      case event {
        ShelvesEmptied(skus:) -> bag.map(skus, with: OutOfStock)
        ShelvesFilled(skus:) -> bag.map(skus, with: BackInStock)
        _ -> bag.from_list([])
      }
    },
    promises: [],
  )
}

fn mail_staff() -> Output(Data, Event) {
  tazuna.send(
    to: mailer.stock_mails(),
    messages: fn(event) {
      bag.from_list(case event {
        ReorderFellOverdue(sku:, ..) -> [
          Mail(to: mailer.staff_inbox, about: ReorderOverdue(sku:)),
        ]
        _ -> []
      })
    },
    promises: [],
  )
}

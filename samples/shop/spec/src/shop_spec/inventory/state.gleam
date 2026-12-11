//// The events that write inventory's data, and the rules the data keep.

import shop_spec/inventory
import shop_spec/orders
import tazuna
import tazuna/bag
import tazuna/table

pub type Event {
  ProductRestocked(sku: String, units: Int)
  StockHeld(order: tazuna.Id, lines: bag.Bag(orders.Line))
  StockHoldFailed(order: tazuna.Id)
  OrderNews(news: orders.OrderEvent)
}

pub fn apply(
  ctx: tazuna.ApplyContext(inventory.Data),
  event: Event,
) -> inventory.Data {
  let data = ctx.data
  case event {
    ProductRestocked(sku:, units:) ->
      inventory.Data(
        ..data,
        stock: table.insert(data.stock, sku, units_of(data.stock, sku) + units),
      )
    StockHeld(order:, lines:) ->
      inventory.Data(
        stock: take_off_shelf(data.stock, lines),
        holds: table.insert(data.holds, order, lines),
      )
    StockHoldFailed(..) -> data
    OrderNews(news: orders.OrderWithdrawn(order:)) ->
      case table.get(data.holds, order) {
        Ok(found) ->
          inventory.Data(
            stock: put_back_on_shelf(data.stock, found),
            holds: table.delete(data.holds, order),
          )
        Error(Nil) -> data
      }
    OrderNews(news: orders.OrderPaid(order:)) ->
      inventory.Data(..data, holds: table.delete(data.holds, order))
    OrderNews(..) -> data
  }
}

pub fn units_of(stock: table.Table(String, Int), sku: String) -> Int {
  case table.get(stock, sku) {
    Ok(units) -> units
    Error(Nil) -> 0
  }
}

fn take_off_shelf(
  stock: table.Table(String, Int),
  lines: bag.Bag(orders.Line),
) -> table.Table(String, Int) {
  table.map_values(stock, with: fn(sku, units) { units - wanted(lines, sku) })
}

fn put_back_on_shelf(
  stock: table.Table(String, Int),
  lines: bag.Bag(orders.Line),
) -> table.Table(String, Int) {
  table.map_values(stock, with: fn(sku, units) { units + wanted(lines, sku) })
}

pub fn wanted(lines: bag.Bag(orders.Line), sku: String) -> Int {
  lines
  |> bag.filter(keeping: fn(line) { line.sku == sku })
  |> bag.sum(of: fn(line) { line.quantity })
}

pub fn invariants() -> List(tazuna.Rule(inventory.Data)) {
  [
    tazuna.rule("no_stock_level_is_negative", fn(data: inventory.Data) {
      table.all(data.stock, satisfying: fn(_sku, units) { units >= 0 })
    }),
    tazuna.rule("every_held_sku_has_a_stock_level", fn(data: inventory.Data) {
      table.all(data.holds, satisfying: fn(_order, found) {
        bag.all(found, satisfying: fn(line) {
          table.get(data.stock, line.sku) != Error(Nil)
        })
      })
    }),
    tazuna.rule("every_held_quantity_is_positive", fn(data: inventory.Data) {
      table.all(data.holds, satisfying: fn(_order, found) {
        bag.all(found, satisfying: fn(line) { line.quantity > 0 })
      })
    }),
  ]
}

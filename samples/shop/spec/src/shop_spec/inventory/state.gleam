//// The events that write inventory's records, and the rules the records keep.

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
  ctx: tazuna.ApplyContext(inventory.Records),
  event: Event,
) -> inventory.Records {
  let records = ctx.records
  case event {
    ProductRestocked(sku:, units:) ->
      inventory.Records(
        ..records,
        stock: table.insert(
          records.stock,
          sku,
          units_of(records.stock, sku) + units,
        ),
      )
    StockHeld(order:, lines:) ->
      inventory.Records(
        stock: take_off_shelf(records.stock, lines),
        holds: table.insert(records.holds, order, lines),
      )
    StockHoldFailed(..) -> records
    OrderNews(news: orders.OrderWithdrawn(order:)) ->
      case table.get(records.holds, order) {
        Ok(found) ->
          inventory.Records(
            stock: put_back_on_shelf(records.stock, found),
            holds: table.delete(records.holds, order),
          )
        Error(Nil) -> records
      }
    OrderNews(news: orders.OrderPaid(order:)) ->
      inventory.Records(..records, holds: table.delete(records.holds, order))
    OrderNews(..) -> records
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

pub fn invariants() -> List(tazuna.Rule(inventory.Records)) {
  [
    tazuna.rule("no stock level is negative", fn(records: inventory.Records) {
      table.all(records.stock, satisfying: fn(_sku, units) { units >= 0 })
    }),
    tazuna.rule(
      "every held SKU has a stock level",
      fn(records: inventory.Records) {
        table.all(records.holds, satisfying: fn(_order, found) {
          bag.all(found, satisfying: fn(line) {
            table.get(records.stock, line.sku) != Error(Nil)
          })
        })
      },
    ),
    tazuna.rule(
      "every held quantity is positive",
      fn(records: inventory.Records) {
        table.all(records.holds, satisfying: fn(_order, found) {
          bag.all(found, satisfying: fn(line) { line.quantity > 0 })
        })
      },
    ),
  ]
}

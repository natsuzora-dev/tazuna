//// Inventory's records, the events that write them, the rules they keep, and
//// the source `stock` that inventory publishes.

import shop_spec/inventory/stock_events.{type StockEvent}
import shop_spec/orders/order_events.{type Line, type OrderEvent}
import tazuna.{type ApplyContext, type Id, type Source}
import tazuna/bag.{type Bag}
import tazuna/table.{type Table}

/// Units on the shelf by SKU, and the lines held for each open order.
pub type Records {
  Records(stock: Table(String, Int), holds: Table(Id, Bag(Line)))
}

pub type Event {
  ProductRestocked(sku: String, units: Int)
  StockHeld(order: Id, lines: Bag(Line))
  StockHoldFailed(order: Id)
  OrderNews(news: OrderEvent)
}

pub fn apply(ctx: ApplyContext(Records), event: Event) -> Records {
  let records = ctx.records
  case event {
    ProductRestocked(sku:, units:) ->
      Records(
        ..records,
        stock: table.insert(
          records.stock,
          sku,
          units_of(records.stock, sku) + units,
        ),
      )
    StockHeld(order:, lines:) ->
      Records(
        stock: take_off_shelf(records.stock, lines),
        holds: table.insert(records.holds, order, lines),
      )
    StockHoldFailed(..) -> records
    OrderNews(news: order_events.OrderCancelled(order:)) ->
      case table.get(records.holds, order) {
        Ok(found) ->
          Records(
            stock: put_back_on_shelf(records.stock, found),
            holds: table.delete(records.holds, order),
          )
        Error(Nil) -> records
      }
    OrderNews(news: order_events.OrderConfirmed(order:)) ->
      Records(..records, holds: table.delete(records.holds, order))
    OrderNews(..) -> records
  }
}

pub fn units_of(stock: Table(String, Int), sku: String) -> Int {
  case table.get(stock, sku) {
    Ok(units) -> units
    Error(Nil) -> 0
  }
}

fn take_off_shelf(
  stock: Table(String, Int),
  lines: Bag(Line),
) -> Table(String, Int) {
  table.map_values(stock, with: fn(sku, units) { units - wanted(lines, sku) })
}

fn put_back_on_shelf(
  stock: Table(String, Int),
  lines: Bag(Line),
) -> Table(String, Int) {
  table.map_values(stock, with: fn(sku, units) { units + wanted(lines, sku) })
}

pub fn wanted(lines: Bag(Line), sku: String) -> Int {
  lines
  |> bag.filter(keeping: fn(line) { line.sku == sku })
  |> bag.sum(of: fn(line) { line.quantity })
}

pub fn invariants() -> List(tazuna.Rule(Records)) {
  [
    tazuna.rule("no stock level is negative", fn(records: Records) {
      table.all(records.stock, satisfying: fn(_sku, units) { units >= 0 })
    }),
    tazuna.rule("every held SKU has a stock level", fn(records: Records) {
      table.all(records.holds, satisfying: fn(_order, found) {
        bag.all(found, satisfying: fn(line) {
          table.get(records.stock, line.sku) != Error(Nil)
        })
      })
    }),
    tazuna.rule("every held quantity is positive", fn(records: Records) {
      table.all(records.holds, satisfying: fn(_order, found) {
        bag.all(found, satisfying: fn(line) { line.quantity > 0 })
      })
    }),
  ]
}

/// The source `stock`. Its type names the records as its owner, so only
/// inventory declares it.
pub fn stock_events() -> Source(Records, StockEvent) {
  tazuna.source(name: "stock")
}

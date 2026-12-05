//// Inventory's records, the events that write them, and the rules they keep.

import shop_spec/orders/events.{type Line, type OrderEvent} as orders_events
import tazuna.{type ApplyContext, type Id, type Rules}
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
        stock: shift(records.stock, lines, -1),
        holds: table.insert(records.holds, order, lines),
      )
    StockHoldFailed(..) -> records
    OrderNews(news: orders_events.OrderCancelled(order:)) ->
      case table.get(records.holds, order) {
        Ok(found) ->
          Records(
            stock: shift(records.stock, found, 1),
            holds: table.delete(records.holds, order),
          )
        Error(Nil) -> records
      }
    OrderNews(news: orders_events.OrderConfirmed(order:)) ->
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

/// The stock with the lines' units taken off the shelf (`sign` -1) or put
/// back (`sign` 1). Every SKU of a hold is already in the table: a held
/// quantity is positive, and `units_of` gives 0 for a SKU the table lacks.
fn shift(
  stock: Table(String, Int),
  lines: Bag(Line),
  sign: Int,
) -> Table(String, Int) {
  table.map_values(stock, with: fn(sku, units) {
    units + sign * wanted(lines, sku)
  })
}

/// The units of `sku` that the lines ask for in all.
pub fn wanted(lines: Bag(Line), sku: String) -> Int {
  lines
  |> bag.filter(keeping: fn(line) { line.sku == sku })
  |> bag.sum(of: fn(line) { line.quantity })
}

pub fn invariants(records: Records) -> Rules {
  [
    #(
      "no stock level is negative",
      table.all(records.stock, satisfying: fn(_sku, units) { units >= 0 }),
    ),
    #(
      "every held quantity is positive",
      table.all(records.holds, satisfying: fn(_order, found) {
        bag.all(found, satisfying: fn(line) { line.quantity > 0 })
      }),
    ),
  ]
}

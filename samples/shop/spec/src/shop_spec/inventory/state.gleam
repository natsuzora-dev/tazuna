import gleam/option.{None, Some}
import shop_spec/events.{type Line, type OrderEvent}
import tazuna.{type ApplyContext, type Id}
import tazuna/bag.{type Bag}
import tazuna/table.{type Table}

/// Units on the shelf by SKU, and the lines held for each open order.
pub type Records {
  Records(stock: Table(String, Int), holds: Table(Id, Bag(Line)))
}

pub type Event {
  Restocked(sku: String, units: Int)
  Held(order: Id, lines: Bag(Line))
  Unavailable(order: Id)
  OrderNews(news: OrderEvent)
}

pub fn apply(ctx: ApplyContext(Records), event: Event) -> Records {
  let records = ctx.records
  case event {
    Restocked(sku, units) ->
      Records(
        ..records,
        stock: table.insert(
          records.stock,
          sku,
          units_of(records.stock, sku) + units,
        ),
      )
    Held(order, lines) ->
      Records(
        stock: shift(records.stock, lines, -1),
        holds: table.insert(records.holds, order, lines),
      )
    Unavailable(_) -> records
    OrderNews(events.OrderCancelled(order)) ->
      case table.get(records.holds, order) {
        Ok(lines) ->
          Records(
            stock: shift(records.stock, lines, 1),
            holds: table.delete(records.holds, order),
          )
        Error(Nil) -> records
      }
    OrderNews(events.OrderConfirmed(order)) ->
      Records(..records, holds: table.delete(records.holds, order))
    OrderNews(_) -> records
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

pub fn invariants(records: Records) -> tazuna.Rules {
  [
    #(
      "no stock level is negative",
      table.all(records.stock, satisfying: fn(_sku, units) { units >= 0 }),
    ),
    #(
      "every held quantity is positive",
      table.all(records.holds, satisfying: fn(_order, lines) {
        bag.all(lines, satisfying: fn(line) { line.quantity > 0 })
      }),
    ),
  ]
}

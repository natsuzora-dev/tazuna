//// The events that write inventory's data, and the rules the data keep.

import shop/catalog
import shop/inventory
import shop/orders
import shop/shipping
import tazuna
import tazuna/bag
import tazuna/duration
import tazuna/instant
import tazuna/table

pub type Event {
  ProductRestocked(sku: String, units: Int)
  StockCounted(sku: String, on_hand: Int)
  DamageWrittenOff(sku: String, units: Int)
  ReorderPolicySet(sku: String, point: Int, units: Int)
  BinAssigned(sku: String, bin: String)
  ReorderPlaced(reorder: tazuna.Id, sku: String, units: Int, supplier: String)
  ReorderReceived(reorder: tazuna.Id, sku: String, units: Int)
  ReorderCancelled(reorder: tazuna.Id)
  StockHeld(order: tazuna.Id, lines: bag.Bag(orders.Line))
  StockHoldFailed(order: tazuna.Id)
  HoldReleased(order: tazuna.Id, lines: bag.Bag(orders.Line))
  HoldSold(order: tazuna.Id, lines: bag.Bag(orders.Line))
  ReturnRestocked(order: tazuna.Id, lines: bag.Bag(orders.Line))
  SkuDiscontinued(sku: String)
  OrderNews(news: orders.OrderEvent)
  ProductNews(news: catalog.ProductEvent)
  ReturnNews(news: shipping.ReturnParcelEvent)
}

pub fn time_to_deliver() -> duration.Duration {
  duration.hours(168)
}

pub fn apply(
  ctx: tazuna.ApplyContext(inventory.Data),
  event: Event,
) -> inventory.Data {
  let data = ctx.data
  case event {
    ProductRestocked(sku:, units:) -> add_units(data, ctx.now, sku, units)
    StockCounted(sku:, on_hand:) ->
      update(data, sku, fn(item) {
        inventory.StockItem(..item, on_hand:, counted_at: ctx.now)
      })
    DamageWrittenOff(sku:, units:) ->
      update(data, sku, fn(item) {
        inventory.StockItem(
          ..item,
          on_hand: item.on_hand - units,
          damaged: item.damaged + units,
        )
      })
    ReorderPolicySet(sku:, point:, units:) ->
      update(data, sku, fn(item) {
        inventory.StockItem(..item, reorder_point: point, reorder_units: units)
      })
    BinAssigned(sku:, bin:) ->
      update(data, sku, fn(item) { inventory.StockItem(..item, bin:) })
    ReorderPlaced(reorder:, sku:, units:, supplier:) ->
      inventory.Data(
        ..data,
        reorders: table.insert(
          data.reorders,
          reorder,
          inventory.Reorder(
            sku:,
            units:,
            supplier:,
            status: inventory.Ordered,
            expected_by: instant.add(ctx.now, time_to_deliver()),
            received_units: 0,
          ),
        ),
      )
    ReorderReceived(reorder:, sku:, units:) -> {
      let data = add_units(data, ctx.now, sku, units)
      set_reorder(data, reorder, fn(found) {
        inventory.Reorder(
          ..found,
          status: inventory.Received,
          received_units: units,
        )
      })
    }
    ReorderCancelled(reorder:) ->
      set_reorder(data, reorder, fn(found) {
        inventory.Reorder(..found, status: inventory.Cancelled)
      })
    StockHeld(order:, lines:) ->
      inventory.Data(
        ..data,
        stock: table.map_values(data.stock, with: fn(sku, item) {
          inventory.StockItem(
            ..item,
            on_hand: item.on_hand - wanted(lines, sku),
          )
        }),
        holds: table.insert(data.holds, order, lines),
      )
    StockHoldFailed(..) -> data
    HoldReleased(order:, lines:) ->
      inventory.Data(
        ..data,
        stock: table.map_values(data.stock, with: fn(sku, item) {
          inventory.StockItem(
            ..item,
            on_hand: item.on_hand + wanted(lines, sku),
          )
        }),
        holds: table.delete(data.holds, order),
      )
    HoldSold(order:, lines:) ->
      inventory.Data(
        ..data,
        stock: table.map_values(data.stock, with: fn(sku, item) {
          inventory.StockItem(..item, sold: item.sold + wanted(lines, sku))
        }),
        holds: table.delete(data.holds, order),
      )
    ReturnRestocked(lines:, ..) ->
      inventory.Data(
        ..data,
        stock: table.map_values(data.stock, with: fn(sku, item) {
          inventory.StockItem(
            ..item,
            on_hand: item.on_hand + wanted(lines, sku),
          )
        }),
      )
    SkuDiscontinued(sku:) ->
      update(data, sku, fn(item) {
        inventory.StockItem(..item, discontinued: True)
      })
    OrderNews(..) | ProductNews(..) | ReturnNews(..) -> data
  }
}

fn add_units(
  data: inventory.Data,
  now: instant.Instant,
  sku: String,
  units: Int,
) -> inventory.Data {
  let item = case table.get(data.stock, sku) {
    Ok(found) -> inventory.StockItem(..found, on_hand: found.on_hand + units)
    Error(Nil) ->
      inventory.StockItem(
        on_hand: units,
        reorder_point: 0,
        reorder_units: 0,
        damaged: 0,
        sold: 0,
        discontinued: False,
        bin: "",
        counted_at: now,
      )
  }
  inventory.Data(..data, stock: table.insert(data.stock, sku, item))
}

fn update(
  data: inventory.Data,
  sku: String,
  change: fn(inventory.StockItem) -> inventory.StockItem,
) -> inventory.Data {
  case table.get(data.stock, sku) {
    Ok(found) ->
      inventory.Data(
        ..data,
        stock: table.insert(data.stock, sku, change(found)),
      )
    Error(Nil) -> data
  }
}

fn set_reorder(
  data: inventory.Data,
  reorder: tazuna.Id,
  change: fn(inventory.Reorder) -> inventory.Reorder,
) -> inventory.Data {
  case table.get(data.reorders, reorder) {
    Ok(found) ->
      inventory.Data(
        ..data,
        reorders: table.insert(data.reorders, reorder, change(found)),
      )
    Error(Nil) -> data
  }
}

pub fn on_hand(
  stock: table.Table(String, inventory.StockItem),
  sku: String,
) -> Int {
  case table.get(stock, sku) {
    Ok(item) -> item.on_hand
    Error(Nil) -> 0
  }
}

pub fn wanted(lines: bag.Bag(orders.Line), sku: String) -> Int {
  lines
  |> bag.filter(keeping: fn(line) { line.sku == sku })
  |> bag.sum(of: fn(line) { line.quantity })
}

pub fn invariants() -> List(tazuna.Rule(inventory.Data)) {
  [
    tazuna.rule("no_stock_level_is_negative", fn(data: inventory.Data) {
      table.all(data.stock, satisfying: fn(_sku, item) { item.on_hand >= 0 })
    }),
    tazuna.rule("no_damage_count_is_negative", fn(data: inventory.Data) {
      table.all(data.stock, satisfying: fn(_sku, item) { item.damaged >= 0 })
    }),
    tazuna.rule("no_sold_count_is_negative", fn(data: inventory.Data) {
      table.all(data.stock, satisfying: fn(_sku, item) { item.sold >= 0 })
    }),
    tazuna.rule("no_reorder_policy_is_negative", fn(data: inventory.Data) {
      table.all(data.stock, satisfying: fn(_sku, item) {
        item.reorder_point >= 0 && item.reorder_units >= 0
      })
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
    tazuna.rule("every_reorder_is_for_a_known_sku", fn(data: inventory.Data) {
      table.all(data.reorders, satisfying: fn(_reorder, found) {
        table.get(data.stock, found.sku) != Error(Nil)
      })
    }),
    tazuna.rule("every_reorder_orders_units", fn(data: inventory.Data) {
      table.all(data.reorders, satisfying: fn(_reorder, found) {
        found.units > 0
      })
    }),
    tazuna.rule(
      "only_a_received_reorder_has_received_units",
      fn(data: inventory.Data) {
        table.all(data.reorders, satisfying: fn(_reorder, found) {
          case found.status {
            inventory.Received -> found.received_units > 0
            _ -> found.received_units == 0
          }
        })
      },
    ),
  ]
}

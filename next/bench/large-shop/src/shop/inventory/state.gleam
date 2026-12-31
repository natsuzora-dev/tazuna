//// Inventory's data, the events that write them, and the rules they keep.

import shop/shared.{type Line}
import tazuna.{type Id, type OwnPast, type Rule}
import tazuna/bag.{type Bag}
import tazuna/duration.{type Duration}
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

/// The stock of one SKU: the units on the shelf that no order holds, when
/// and how much to reorder, the units written off and sold so far, whether
/// the product is discontinued, where it sits, and when staff last counted.
pub type StockItem {
  StockItem(
    on_hand: Int,
    reorder_point: Int,
    reorder_units: Int,
    damaged: Int,
    sold: Int,
    discontinued: Bool,
    bin: String,
    counted_at: Instant,
  )
}

pub type ReorderStatus {
  Ordered
  Received
  Cancelled
}

/// Units of a SKU ordered from a supplier, due by `expected_by`. `overdue`
/// says that the staff were told it is late.
pub type Reorder {
  Reorder(
    sku: String,
    units: Int,
    supplier: String,
    status: ReorderStatus,
    expected_by: Instant,
    received_units: Int,
    overdue: Bool,
  )
}

pub type Data {
  Data(
    stock: Table(String, StockItem),
    holds: Table(Id, Bag(Line)),
    reorders: Table(Id, Reorder),
  )
}

pub type Event {
  ProductRestocked(sku: String, units: Int, at: Instant)
  StockCounted(sku: String, on_hand: Int, at: Instant)
  DamageWrittenOff(sku: String, units: Int)
  ReorderPolicySet(sku: String, point: Int, units: Int)
  BinAssigned(sku: String, bin: String)
  ReorderPlaced(
    reorder: Id,
    sku: String,
    units: Int,
    supplier: String,
    expected_by: Instant,
  )
  ReorderReceived(reorder: Id, sku: String, units: Int, at: Instant)
  ReorderCancelled(reorder: Id)
  ReorderFellOverdue(reorder: Id, sku: String)
  StockHeld(order: Id, lines: Bag(Line))
  StockHoldFailed(order: Id)
  HoldReleased(order: Id, lines: Bag(Line))
  HoldSold(order: Id, lines: Bag(Line))
  ReturnRestocked(order: Id, lines: Bag(Line))
  SkuDiscontinued(sku: String)
  /// The last unit of these SKUs left the shelf.
  ShelvesEmptied(skus: Bag(String))
  /// These SKUs have units on the shelf again.
  ShelvesFilled(skus: Bag(String))
}

pub fn time_to_deliver() -> Duration {
  duration.hours(168)
}

pub fn apply(data: Data, event: Event) -> Data {
  case event {
    ProductRestocked(sku:, units:, at:) -> add_units(data, at, sku, units)
    StockCounted(sku:, on_hand:, at:) ->
      update(data, sku, fn(item) { StockItem(..item, on_hand:, counted_at: at) })
    DamageWrittenOff(sku:, units:) ->
      update(data, sku, fn(item) {
        StockItem(
          ..item,
          on_hand: item.on_hand - units,
          damaged: item.damaged + units,
        )
      })
    ReorderPolicySet(sku:, point:, units:) ->
      update(data, sku, fn(item) {
        StockItem(..item, reorder_point: point, reorder_units: units)
      })
    BinAssigned(sku:, bin:) ->
      update(data, sku, fn(item) { StockItem(..item, bin:) })
    ReorderPlaced(reorder:, sku:, units:, supplier:, expected_by:) -> {
      let new =
        Reorder(
          sku:,
          units:,
          supplier:,
          status: Ordered,
          expected_by:,
          received_units: 0,
          overdue: False,
        )
      Data(..data, reorders: table.insert(data.reorders, reorder, new))
    }
    ReorderReceived(reorder:, sku:, units:, at:) ->
      set_reorder(add_units(data, at, sku, units), reorder, fn(found) {
        Reorder(..found, status: Received, received_units: units)
      })
    ReorderCancelled(reorder:) ->
      set_reorder(data, reorder, fn(found) {
        Reorder(..found, status: Cancelled)
      })
    ReorderFellOverdue(reorder:, ..) ->
      set_reorder(data, reorder, fn(found) { Reorder(..found, overdue: True) })
    StockHeld(order:, lines:) ->
      Data(
        ..data,
        stock: table.map_values(data.stock, with: fn(sku, item) {
          StockItem(..item, on_hand: item.on_hand - wanted(lines, sku))
        }),
        holds: table.insert(data.holds, order, lines),
      )
    HoldReleased(order:, lines:) ->
      Data(
        ..data,
        stock: put_back(data.stock, lines),
        holds: table.delete(data.holds, order),
      )
    HoldSold(order:, lines:) ->
      Data(
        ..data,
        stock: table.map_values(data.stock, with: fn(sku, item) {
          StockItem(..item, sold: item.sold + wanted(lines, sku))
        }),
        holds: table.delete(data.holds, order),
      )
    ReturnRestocked(lines:, ..) ->
      Data(..data, stock: put_back(data.stock, lines))
    SkuDiscontinued(sku:) ->
      update(data, sku, fn(item) { StockItem(..item, discontinued: True) })
    StockHoldFailed(..) | ShelvesEmptied(..) | ShelvesFilled(..) -> data
  }
}

fn put_back(
  stock: Table(String, StockItem),
  lines: Bag(Line),
) -> Table(String, StockItem) {
  table.map_values(stock, with: fn(sku, item) {
    StockItem(..item, on_hand: item.on_hand + wanted(lines, sku))
  })
}

fn add_units(data: Data, now: Instant, sku: String, units: Int) -> Data {
  let item = case table.get(data.stock, sku) {
    Ok(found) -> StockItem(..found, on_hand: found.on_hand + units)
    Error(Nil) ->
      StockItem(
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
  Data(..data, stock: table.insert(data.stock, sku, item))
}

fn update(data: Data, sku: String, change: fn(StockItem) -> StockItem) -> Data {
  case table.get(data.stock, sku) {
    Ok(found) ->
      Data(..data, stock: table.insert(data.stock, sku, change(found)))
    Error(Nil) -> data
  }
}

fn set_reorder(data: Data, id: Id, change: fn(Reorder) -> Reorder) -> Data {
  case table.get(data.reorders, id) {
    Ok(found) ->
      Data(..data, reorders: table.insert(data.reorders, id, change(found)))
    Error(Nil) -> data
  }
}

pub fn on_hand(data: Data, sku: String) -> Int {
  case table.get(data.stock, sku) {
    Ok(item) -> item.on_hand
    Error(Nil) -> 0
  }
}

/// Units of the SKU across the lines, which may name it more than once.
pub fn wanted(lines: Bag(Line), sku: String) -> Int {
  bag.sum(
    bag.filter(lines, keeping: fn(line) { line.sku == sku }),
    of: fn(line) { line.quantity },
  )
}

type Always =
  Rule(fn(Data, OwnPast(Event)) -> Bool)

pub fn no_stock_level_is_negative() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.stock, satisfying: fn(_sku, item) { item.on_hand >= 0 })
  })
}

pub fn no_damage_count_is_negative() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.stock, satisfying: fn(_sku, item) { item.damaged >= 0 })
  })
}

pub fn no_sold_count_is_negative() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.stock, satisfying: fn(_sku, item) { item.sold >= 0 })
  })
}

pub fn no_reorder_policy_is_negative() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.stock, satisfying: fn(_sku, item) {
      item.reorder_point >= 0 && item.reorder_units >= 0
    })
  })
}

pub fn every_held_sku_has_a_stock_level() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.holds, satisfying: fn(_order, lines) {
      bag.all(lines, satisfying: fn(line) {
        table.get(data.stock, line.sku) != Error(Nil)
      })
    })
  })
}

pub fn every_held_quantity_is_positive() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.holds, satisfying: fn(_order, lines) {
      bag.all(lines, satisfying: fn(line) { line.quantity > 0 })
    })
  })
}

pub fn every_reorder_is_for_a_known_sku() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.reorders, satisfying: fn(_reorder, found) {
      table.get(data.stock, found.sku) != Error(Nil)
    })
  })
}

pub fn every_reorder_orders_units() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.reorders, satisfying: fn(_reorder, found) { found.units > 0 })
  })
}

pub fn only_a_received_reorder_has_received_units() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.reorders, satisfying: fn(_reorder, found) {
      case found.status {
        Received -> found.received_units > 0
        _ -> found.received_units == 0
      }
    })
  })
}

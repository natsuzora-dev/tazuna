//// Inventory's commands, with the inputs they take and the rejections they give.

import shop/caller
import shop/inventory
import shop/inventory/state
import shop/orders
import tazuna
import tazuna/bag
import tazuna/table

pub type Rejection {
  AlreadyHeld
  QuantityNotPositive
  NoSuchSku
  SkuDiscontinued
  NotEnoughOnHand
  NoSuchReorder
  NotOrdered
  ReorderAlreadyOpen
  NoReorderPolicy
  NoSuchHold
}

pub type Delivery {
  Delivery(sku: String, units: Int)
}

pub type StockCount {
  StockCount(sku: String, on_hand: Int)
}

pub type Damage {
  Damage(sku: String, units: Int)
}

pub type ReorderPolicy {
  ReorderPolicy(sku: String, point: Int, units: Int)
}

pub type BinAssignment {
  BinAssignment(sku: String, bin: String)
}

pub type NewReorder {
  NewReorder(sku: String, units: Int, supplier: String)
}

pub type ReorderReceipt {
  ReorderReceipt(reorder: tazuna.Id, units: Int)
}

pub type Hold {
  Hold(order: tazuna.Id, lines: bag.Bag(orders.Line))
}

pub const max_reorder_units: Int = 1000

/// The supplier an automatic reorder goes to.
pub const preferred_supplier: String = "preferred"

pub fn restock_product() -> tazuna.Command(
  inventory.Data,
  state.Event,
  caller.Caller,
  Delivery,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Staff, [caller.Warehouse]),
    validates: [
      tazuna.rule("sku_is_not_empty", fn(payload: Delivery) {
        payload.sku != ""
      }),
      tazuna.rule("units_are_positive", fn(payload: Delivery) {
        payload.units > 0
      }),
    ],
    decide: fn(
      ctx: tazuna.CommandContext(inventory.Data, caller.Caller, Delivery),
    ) {
      use <- tazuna.require(
        !is_discontinued(ctx.data, ctx.payload.sku),
        or: SkuDiscontinued,
      )
      Ok([
        state.ProductRestocked(sku: ctx.payload.sku, units: ctx.payload.units),
      ])
    },
    ensures: [],
  )
}

fn is_discontinued(data: inventory.Data, sku: String) -> Bool {
  case table.get(data.stock, sku) {
    Ok(item) -> item.discontinued
    Error(Nil) -> False
  }
}

pub fn count_stock() -> tazuna.Command(
  inventory.Data,
  state.Event,
  caller.Caller,
  StockCount,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Warehouse, []),
    validates: [
      tazuna.rule("count_is_not_negative", fn(payload: StockCount) {
        payload.on_hand >= 0
      }),
    ],
    decide: fn(
      ctx: tazuna.CommandContext(inventory.Data, caller.Caller, StockCount),
    ) {
      use _item <- table.lookup(ctx.data.stock, ctx.payload.sku, or: NoSuchSku)
      Ok([
        state.StockCounted(sku: ctx.payload.sku, on_hand: ctx.payload.on_hand),
      ])
    },
    ensures: [],
  )
}

pub fn write_off_damaged() -> tazuna.Command(
  inventory.Data,
  state.Event,
  caller.Caller,
  Damage,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Warehouse, []),
    validates: [
      tazuna.rule("units_are_positive", fn(payload: Damage) {
        payload.units > 0
      }),
    ],
    decide: fn(
      ctx: tazuna.CommandContext(inventory.Data, caller.Caller, Damage),
    ) {
      use item <- table.lookup(ctx.data.stock, ctx.payload.sku, or: NoSuchSku)
      use <- tazuna.require(
        ctx.payload.units <= item.on_hand,
        or: NotEnoughOnHand,
      )
      Ok([
        state.DamageWrittenOff(sku: ctx.payload.sku, units: ctx.payload.units),
      ])
    },
    ensures: [],
  )
}

pub fn set_reorder_policy() -> tazuna.Command(
  inventory.Data,
  state.Event,
  caller.Caller,
  ReorderPolicy,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Staff, []),
    validates: [
      tazuna.rule("point_is_not_negative", fn(payload: ReorderPolicy) {
        payload.point >= 0
      }),
      tazuna.rule(
        "units_are_0_to_the_most_a_supplier_takes",
        fn(payload: ReorderPolicy) {
          payload.units >= 0 && payload.units <= max_reorder_units
        },
      ),
    ],
    decide: fn(
      ctx: tazuna.CommandContext(inventory.Data, caller.Caller, ReorderPolicy),
    ) {
      let p = ctx.payload
      use _item <- table.lookup(ctx.data.stock, p.sku, or: NoSuchSku)
      Ok([state.ReorderPolicySet(sku: p.sku, point: p.point, units: p.units)])
    },
    ensures: [],
  )
}

pub fn assign_bin() -> tazuna.Command(
  inventory.Data,
  state.Event,
  caller.Caller,
  BinAssignment,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Warehouse, []),
    validates: [
      tazuna.rule("bin_is_not_empty", fn(payload: BinAssignment) {
        payload.bin != ""
      }),
    ],
    decide: fn(
      ctx: tazuna.CommandContext(inventory.Data, caller.Caller, BinAssignment),
    ) {
      use _item <- table.lookup(ctx.data.stock, ctx.payload.sku, or: NoSuchSku)
      Ok([state.BinAssigned(sku: ctx.payload.sku, bin: ctx.payload.bin)])
    },
    ensures: [],
  )
}

pub fn place_reorder() -> tazuna.Command(
  inventory.Data,
  state.Event,
  caller.Caller,
  NewReorder,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Staff, []),
    validates: [
      tazuna.rule(
        "units_are_1_to_the_most_a_supplier_takes",
        fn(payload: NewReorder) {
          payload.units >= 1 && payload.units <= max_reorder_units
        },
      ),
      tazuna.rule("supplier_is_named", fn(payload: NewReorder) {
        payload.supplier != ""
      }),
    ],
    decide: fn(
      ctx: tazuna.CommandContext(inventory.Data, caller.Caller, NewReorder),
    ) {
      let p = ctx.payload
      use item <- table.lookup(ctx.data.stock, p.sku, or: NoSuchSku)
      use <- tazuna.require(!item.discontinued, or: SkuDiscontinued)
      Ok([
        state.ReorderPlaced(
          reorder: new_reorder(ctx.fresh),
          sku: p.sku,
          units: p.units,
          supplier: p.supplier,
        ),
      ])
    },
    ensures: [],
  )
}

pub fn new_reorder(fresh: tazuna.Fresh) -> tazuna.Id {
  tazuna.fresh(fresh, "reorder")
}

pub fn receive_reorder() -> tazuna.Command(
  inventory.Data,
  state.Event,
  caller.Caller,
  ReorderReceipt,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Warehouse, []),
    validates: [
      tazuna.rule("units_are_positive", fn(payload: ReorderReceipt) {
        payload.units > 0
      }),
    ],
    decide: fn(
      ctx: tazuna.CommandContext(inventory.Data, caller.Caller, ReorderReceipt),
    ) {
      let p = ctx.payload
      use found <- table.lookup(ctx.data.reorders, p.reorder, or: NoSuchReorder)
      use <- tazuna.require(found.status == inventory.Ordered, or: NotOrdered)
      Ok([
        state.ReorderReceived(
          reorder: p.reorder,
          sku: found.sku,
          units: p.units,
        ),
      ])
    },
    ensures: [],
  )
}

pub fn cancel_reorder() -> tazuna.Command(
  inventory.Data,
  state.Event,
  caller.Caller,
  tazuna.Id,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Staff, []),
    validates: [],
    decide: fn(
      ctx: tazuna.CommandContext(inventory.Data, caller.Caller, tazuna.Id),
    ) {
      use found <- table.lookup(
        ctx.data.reorders,
        ctx.payload,
        or: NoSuchReorder,
      )
      use <- tazuna.require(found.status == inventory.Ordered, or: NotOrdered)
      Ok([state.ReorderCancelled(reorder: ctx.payload)])
    },
    ensures: [],
  )
}

pub fn hold_stock() -> tazuna.OwnCommand(
  inventory.Data,
  state.Event,
  Hold,
  Rejection,
) {
  tazuna.own_command(
    validates: [],
    decide: fn(ctx: tazuna.OwnCommandContext(inventory.Data, Hold)) {
      let Hold(order:, lines:) = ctx.payload
      let stock = ctx.data.stock
      use <- tazuna.require(
        table.get(ctx.data.holds, order) == Error(Nil),
        or: AlreadyHeld,
      )
      use <- tazuna.require(
        bag.all(lines, satisfying: fn(line) { line.quantity > 0 }),
        or: QuantityNotPositive,
      )
      case
        bag.all(lines, satisfying: fn(line) {
          state.wanted(lines, line.sku) <= state.on_hand(stock, line.sku)
        })
      {
        True -> Ok([state.StockHeld(order:, lines:)])
        False -> Ok([state.StockHoldFailed(order:)])
      }
    },
    ensures: [],
  )
}

pub fn release_hold() -> tazuna.OwnCommand(
  inventory.Data,
  state.Event,
  tazuna.Id,
  Rejection,
) {
  tazuna.own_command(
    validates: [],
    decide: fn(ctx: tazuna.OwnCommandContext(inventory.Data, tazuna.Id)) {
      use lines <- table.lookup(ctx.data.holds, ctx.payload, or: NoSuchHold)
      Ok([state.HoldReleased(order: ctx.payload, lines:)])
    },
    ensures: [],
  )
}

pub fn sell_held_stock() -> tazuna.OwnCommand(
  inventory.Data,
  state.Event,
  tazuna.Id,
  Rejection,
) {
  tazuna.own_command(
    validates: [],
    decide: fn(ctx: tazuna.OwnCommandContext(inventory.Data, tazuna.Id)) {
      use lines <- table.lookup(ctx.data.holds, ctx.payload, or: NoSuchHold)
      Ok([state.HoldSold(order: ctx.payload, lines:)])
    },
    ensures: [],
  )
}

/// Puts returned lines back on the shelf. The lines come from shipping, so
/// their quantities are checked here rather than trusted.
pub fn restock_returned() -> tazuna.OwnCommand(
  inventory.Data,
  state.Event,
  Hold,
  Rejection,
) {
  tazuna.own_command(
    validates: [],
    decide: fn(ctx: tazuna.OwnCommandContext(inventory.Data, Hold)) {
      let Hold(order:, lines:) = ctx.payload
      use <- tazuna.require(
        bag.all(lines, satisfying: fn(line) { line.quantity > 0 }),
        or: QuantityNotPositive,
      )
      Ok([state.ReturnRestocked(order:, lines:)])
    },
    ensures: [],
  )
}

pub fn discontinue_sku() -> tazuna.OwnCommand(
  inventory.Data,
  state.Event,
  String,
  Rejection,
) {
  tazuna.own_command(
    validates: [],
    decide: fn(ctx: tazuna.OwnCommandContext(inventory.Data, String)) {
      use item <- table.lookup(ctx.data.stock, ctx.payload, or: NoSuchSku)
      use <- tazuna.require(!item.discontinued, or: SkuDiscontinued)
      Ok([state.SkuDiscontinued(sku: ctx.payload)])
    },
    ensures: [],
  )
}

/// Reorders a SKU that fell to its reorder point, unless a reorder of it is
/// already on its way.
pub fn auto_reorder() -> tazuna.OwnCommand(
  inventory.Data,
  state.Event,
  String,
  Rejection,
) {
  tazuna.own_command(
    validates: [],
    decide: fn(ctx: tazuna.OwnCommandContext(inventory.Data, String)) {
      let sku = ctx.payload
      use item <- table.lookup(ctx.data.stock, sku, or: NoSuchSku)
      use <- tazuna.require(!item.discontinued, or: SkuDiscontinued)
      use <- tazuna.require(item.reorder_units > 0, or: NoReorderPolicy)
      use <- tazuna.require(
        !table.any(ctx.data.reorders, satisfying: fn(_reorder, found) {
          found.sku == sku && found.status == inventory.Ordered
        }),
        or: ReorderAlreadyOpen,
      )
      Ok([
        state.ReorderPlaced(
          reorder: new_reorder(ctx.fresh),
          sku:,
          units: item.reorder_units,
          supplier: preferred_supplier,
        ),
      ])
    },
    ensures: [],
  )
}

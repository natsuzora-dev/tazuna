//// Inventory's commands, with what they are asked and why they refuse.

import shop/inventory/state.{
  type Data, type Event, BinAssigned, DamageWrittenOff, Ordered,
  ProductRestocked, ReorderCancelled, ReorderPlaced, ReorderPolicySet,
  ReorderReceived, ShelvesEmptied, ShelvesFilled, StockCounted,
}
import shop/shared.{type Caller, Staff, Warehouse, refuse}
import tazuna.{type Ask, type Id, type Input, type Rule, type Step}
import tazuna/bag
import tazuna/instant
import tazuna/table

pub type Refusal {
  NoSuchSku
  Discontinued
  NotEnoughOnHand
  NoSuchReorder
  NotOrdered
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
  ReorderReceipt(reorder: Id, units: Int)
}

pub const max_reorder_units: Int = 1000

/// The supplier an automatic reorder goes to.
pub const preferred_supplier: String = "preferred"

/// The event, which SKUs it takes the last unit of or puts units back of,
/// and what follows.
pub fn with_shelves(
  data: Data,
  event: Event,
  then: fn(Data) -> List(Event),
) -> List(Event) {
  let after = state.apply(data, event)
  let emptied =
    table.keys(
      table.filter(after.stock, keeping: fn(sku, item) {
        item.on_hand == 0 && state.on_hand(data, sku) > 0
      }),
    )
  let filled =
    table.keys(
      table.filter(after.stock, keeping: fn(sku, item) {
        item.on_hand > 0 && state.on_hand(data, sku) == 0
      }),
    )
  case bag.size(emptied) == 0 && bag.size(filled) == 0 {
    True -> [event, ..then(after)]
    False -> [
      event,
      ShelvesEmptied(skus: emptied),
      ShelvesFilled(skus: filled),
      ..then(after)
    ]
  }
}

pub fn nothing_more(_after: Data) -> List(Event) {
  []
}

/// Reorders a SKU that fell to its reorder point, unless a reorder of it is
/// already on its way.
fn reorder_if_low(data: Data, sku: String, step: Step) -> List(Event) {
  let on_its_way =
    table.any(data.reorders, satisfying: fn(_reorder, found) {
      found.sku == sku && found.status == Ordered
    })
  case table.get(data.stock, sku) {
    Ok(item)
      if item.on_hand <= item.reorder_point
      && item.reorder_units > 0
      && !item.discontinued
      && !on_its_way
    -> [reorder(step, sku, item.reorder_units, preferred_supplier)]
    _ -> []
  }
}

fn reorder(step: Step, sku: String, units: Int, supplier: String) -> Event {
  ReorderPlaced(
    reorder: tazuna.new_id(step, "reorder"),
    sku:,
    units:,
    supplier:,
    expected_by: instant.add(step.now, state.time_to_deliver()),
  )
}

pub fn restock_product() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff || ask.who == Warehouse },
    requires: [sku_is_not_empty(), restocked_units_are_positive()],
    events: fn(data: Data, ask: Ask(Caller, Delivery), step: Step) {
      let Delivery(sku:, units:) = ask.what
      use <- refuse(unless: !is_discontinued(data, sku), with: Discontinued)
      let restocked = ProductRestocked(sku:, units:, at: step.now)
      Ok(with_shelves(data, restocked, nothing_more))
    },
    ensures: [],
  )
}

fn sku_is_not_empty() -> Rule(fn(Delivery) -> Bool) {
  tazuna.rule(fn(new: Delivery) { new.sku != "" })
}

fn restocked_units_are_positive() -> Rule(fn(Delivery) -> Bool) {
  tazuna.rule(fn(new: Delivery) { new.units > 0 })
}

fn is_discontinued(data: Data, sku: String) -> Bool {
  case table.get(data.stock, sku) {
    Ok(item) -> item.discontinued
    Error(Nil) -> False
  }
}

pub fn count_stock() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Warehouse },
    requires: [count_is_not_negative()],
    events: fn(data: Data, ask: Ask(Caller, StockCount), step: Step) {
      let StockCount(sku:, on_hand:) = ask.what
      use _item <- table.lookup(data.stock, sku, or: NoSuchSku)
      Ok(
        with_shelves(
          data,
          StockCounted(sku:, on_hand:, at: step.now),
          fn(after) { reorder_if_low(after, sku, step) },
        ),
      )
    },
    ensures: [],
  )
}

fn count_is_not_negative() -> Rule(fn(StockCount) -> Bool) {
  tazuna.rule(fn(new: StockCount) { new.on_hand >= 0 })
}

pub fn write_off_damaged() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Warehouse },
    requires: [damaged_units_are_positive()],
    events: fn(data: Data, ask: Ask(Caller, Damage), step: Step) {
      let Damage(sku:, units:) = ask.what
      use item <- table.lookup(data.stock, sku, or: NoSuchSku)
      use <- refuse(unless: units <= item.on_hand, with: NotEnoughOnHand)
      Ok(
        with_shelves(data, DamageWrittenOff(sku:, units:), fn(after) {
          reorder_if_low(after, sku, step)
        }),
      )
    },
    ensures: [],
  )
}

fn damaged_units_are_positive() -> Rule(fn(Damage) -> Bool) {
  tazuna.rule(fn(new: Damage) { new.units > 0 })
}

pub fn set_reorder_policy() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [
      point_is_not_negative(),
      units_are_0_to_the_most_a_supplier_takes(),
    ],
    events: fn(data: Data, ask: Ask(Caller, ReorderPolicy), _step) {
      let ReorderPolicy(sku:, point:, units:) = ask.what
      use _item <- table.lookup(data.stock, sku, or: NoSuchSku)
      Ok([ReorderPolicySet(sku:, point:, units:)])
    },
    ensures: [],
  )
}

fn point_is_not_negative() -> Rule(fn(ReorderPolicy) -> Bool) {
  tazuna.rule(fn(new: ReorderPolicy) { new.point >= 0 })
}

fn units_are_0_to_the_most_a_supplier_takes() -> Rule(fn(ReorderPolicy) -> Bool) {
  tazuna.rule(fn(new: ReorderPolicy) {
    new.units >= 0 && new.units <= max_reorder_units
  })
}

pub fn assign_bin() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Warehouse },
    requires: [bin_is_not_empty()],
    events: fn(data: Data, ask: Ask(Caller, BinAssignment), _step) {
      let BinAssignment(sku:, bin:) = ask.what
      use _item <- table.lookup(data.stock, sku, or: NoSuchSku)
      Ok([BinAssigned(sku:, bin:)])
    },
    ensures: [],
  )
}

fn bin_is_not_empty() -> Rule(fn(BinAssignment) -> Bool) {
  tazuna.rule(fn(new: BinAssignment) { new.bin != "" })
}

pub fn place_reorder() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [units_are_1_to_the_most_a_supplier_takes(), supplier_is_named()],
    events: fn(data: Data, ask: Ask(Caller, NewReorder), step: Step) {
      let NewReorder(sku:, units:, supplier:) = ask.what
      use item <- table.lookup(data.stock, sku, or: NoSuchSku)
      use <- refuse(unless: !item.discontinued, with: Discontinued)
      Ok([reorder(step, sku, units, supplier)])
    },
    ensures: [],
  )
}

fn units_are_1_to_the_most_a_supplier_takes() -> Rule(fn(NewReorder) -> Bool) {
  tazuna.rule(fn(new: NewReorder) {
    new.units >= 1 && new.units <= max_reorder_units
  })
}

fn supplier_is_named() -> Rule(fn(NewReorder) -> Bool) {
  tazuna.rule(fn(new: NewReorder) { new.supplier != "" })
}

pub fn receive_reorder() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Warehouse },
    requires: [received_units_are_positive()],
    events: fn(data: Data, ask: Ask(Caller, ReorderReceipt), step: Step) {
      let ReorderReceipt(reorder:, units:) = ask.what
      use found <- table.lookup(data.reorders, reorder, or: NoSuchReorder)
      use <- refuse(unless: found.status == Ordered, with: NotOrdered)
      let received =
        ReorderReceived(reorder:, sku: found.sku, units:, at: step.now)
      Ok(with_shelves(data, received, nothing_more))
    },
    ensures: [],
  )
}

fn received_units_are_positive() -> Rule(fn(ReorderReceipt) -> Bool) {
  tazuna.rule(fn(new: ReorderReceipt) { new.units > 0 })
}

pub fn cancel_reorder() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), _step) {
      use found <- table.lookup(data.reorders, ask.what, or: NoSuchReorder)
      use <- refuse(unless: found.status == Ordered, with: NotOrdered)
      Ok([ReorderCancelled(reorder: ask.what)])
    },
    ensures: [],
  )
}

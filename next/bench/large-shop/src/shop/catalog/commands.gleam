//// The catalog's commands, with what they are asked and why they refuse.
//// Only staff edit the catalog.

import shop/catalog/state.{
  type Data, type Event, type Product, type TaxClass, Archived, CategoryCreated,
  CategoryHidden, Listed, PriceSet, ProductCreated, ProductHidden, ProductMoved,
  ProductRenamed, ProductRetired, ProductShown, TaxClassSet, Unlisted, WeightSet,
  max_weight_grams,
}
import shop/shared.{type Caller, Staff, Warehouse, refuse}
import tazuna.{type Ask, type Change, type Input, type Rule, type Step}
import tazuna/table

pub type Refusal {
  ProductExists
  NoSuchProduct
  ProductIsArchived
  NoSuchCategory
  CategoryExists
  CategoryIsHidden
  CompareAtNotAbovePrice
  NotUnlisted
  NotListed
}

pub type NewProduct {
  NewProduct(
    sku: String,
    name: String,
    category: String,
    price: Int,
    tax_class: TaxClass,
    weight_grams: Int,
  )
}

pub type Rename {
  Rename(sku: String, name: String, description: String)
}

pub type NewPrice {
  NewPrice(sku: String, price: Int, compare_at: Int)
}

pub type TaxClassChange {
  TaxClassChange(sku: String, tax_class: TaxClass)
}

pub type WeightChange {
  WeightChange(sku: String, weight_grams: Int)
}

pub type CategoryMove {
  CategoryMove(sku: String, category: String)
}

pub type NewCategory {
  NewCategory(code: String, title: String)
}

fn is_a_weight(grams: Int) -> Bool {
  grams >= 1 && grams <= max_weight_grams
}

pub fn create_product() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [
      new_sku_is_not_empty(),
      new_name_is_not_empty(),
      new_price_is_positive(),
      new_weight_is_within_the_carrier_limit(),
    ],
    events: fn(data: Data, ask: Ask(Caller, NewProduct), step: Step) {
      let NewProduct(sku:, name:, category:, price:, tax_class:, weight_grams:) =
        ask.what
      use <- refuse(
        unless: table.get(data.products, sku) == Error(Nil),
        with: ProductExists,
      )
      use _found <- table.lookup(data.categories, category, or: NoSuchCategory)
      Ok([
        ProductCreated(
          sku:,
          name:,
          category:,
          price:,
          tax_class:,
          weight_grams:,
          at: step.now,
        ),
      ])
    },
    ensures: [a_new_product_starts_unlisted()],
  )
}

fn new_sku_is_not_empty() -> Rule(fn(NewProduct) -> Bool) {
  tazuna.rule(fn(new: NewProduct) { new.sku != "" })
}

fn new_name_is_not_empty() -> Rule(fn(NewProduct) -> Bool) {
  tazuna.rule(fn(new: NewProduct) { new.name != "" })
}

fn new_price_is_positive() -> Rule(fn(NewProduct) -> Bool) {
  tazuna.rule(fn(new: NewProduct) { new.price > 0 })
}

fn new_weight_is_within_the_carrier_limit() -> Rule(fn(NewProduct) -> Bool) {
  tazuna.rule(fn(new: NewProduct) { is_a_weight(new.weight_grams) })
}

fn a_new_product_starts_unlisted() -> Rule(
  fn(Change(Data), Ask(Caller, NewProduct), Step) -> Bool,
) {
  tazuna.rule(fn(data: Change(Data), ask: Ask(Caller, NewProduct), _step) {
    case table.get(data.after.products, ask.what.sku) {
      Ok(found) -> found.visibility == Unlisted
      Error(Nil) -> False
    }
  })
}

/// The product of `sku`, if it exists and is not archived.
fn editable(
  data: Data,
  sku: String,
  then: fn(Product) -> Result(List(Event), Refusal),
) -> Result(List(Event), Refusal) {
  use found <- table.lookup(data.products, sku, or: NoSuchProduct)
  use <- refuse(unless: found.visibility != Archived, with: ProductIsArchived)
  then(found)
}

pub fn rename_product() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [name_is_not_empty()],
    events: fn(data: Data, ask: Ask(Caller, Rename), _step) {
      let Rename(sku:, name:, description:) = ask.what
      use _found <- editable(data, sku)
      Ok([ProductRenamed(sku:, name:, description:)])
    },
    ensures: [],
  )
}

fn name_is_not_empty() -> Rule(fn(Rename) -> Bool) {
  tazuna.rule(fn(new: Rename) { new.name != "" })
}

pub fn set_price() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [price_is_positive(), compare_at_is_not_negative()],
    events: fn(data: Data, ask: Ask(Caller, NewPrice), _step) {
      let NewPrice(sku:, price:, compare_at:) = ask.what
      use _found <- editable(data, sku)
      use <- refuse(
        unless: compare_at == 0 || compare_at > price,
        with: CompareAtNotAbovePrice,
      )
      Ok([PriceSet(sku:, price:, compare_at:)])
    },
    ensures: [],
  )
}

fn price_is_positive() -> Rule(fn(NewPrice) -> Bool) {
  tazuna.rule(fn(new: NewPrice) { new.price > 0 })
}

fn compare_at_is_not_negative() -> Rule(fn(NewPrice) -> Bool) {
  tazuna.rule(fn(new: NewPrice) { new.compare_at >= 0 })
}

pub fn set_tax_class() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, TaxClassChange), _step) {
      let TaxClassChange(sku:, tax_class:) = ask.what
      use _found <- editable(data, sku)
      Ok([TaxClassSet(sku:, tax_class:)])
    },
    ensures: [],
  )
}

pub fn set_weight() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff || ask.who == Warehouse },
    requires: [weight_is_within_the_carrier_limit()],
    events: fn(data: Data, ask: Ask(Caller, WeightChange), _step) {
      let WeightChange(sku:, weight_grams:) = ask.what
      use _found <- editable(data, sku)
      Ok([WeightSet(sku:, weight_grams:)])
    },
    ensures: [],
  )
}

fn weight_is_within_the_carrier_limit() -> Rule(fn(WeightChange) -> Bool) {
  tazuna.rule(fn(new: WeightChange) { is_a_weight(new.weight_grams) })
}

pub fn move_to_category() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, CategoryMove), _step) {
      let CategoryMove(sku:, category:) = ask.what
      use found <- editable(data, sku)
      use to <- table.lookup(data.categories, category, or: NoSuchCategory)
      use <- refuse(
        unless: to.visible || found.visibility != Listed,
        with: CategoryIsHidden,
      )
      Ok([ProductMoved(sku:, category:)])
    },
    ensures: [],
  )
}

pub fn list_product() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, String), _step) {
      use found <- editable(data, ask.what)
      use <- refuse(unless: found.visibility == Unlisted, with: NotUnlisted)
      use category <- table.lookup(
        data.categories,
        found.category,
        or: NoSuchCategory,
      )
      use <- refuse(unless: category.visible, with: CategoryIsHidden)
      Ok([ProductShown(sku: ask.what, price: found.price)])
    },
    ensures: [],
  )
}

pub fn unlist_product() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, String), _step) {
      use found <- editable(data, ask.what)
      use <- refuse(unless: found.visibility == Listed, with: NotListed)
      Ok([ProductHidden(sku: ask.what)])
    },
    ensures: [],
  )
}

pub fn archive_product() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, String), _step) {
      use _found <- editable(data, ask.what)
      Ok([ProductRetired(sku: ask.what)])
    },
    ensures: [],
  )
}

pub fn create_category() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [code_is_not_empty(), title_is_not_empty()],
    events: fn(data: Data, ask: Ask(Caller, NewCategory), _step) {
      let NewCategory(code:, title:) = ask.what
      use <- refuse(
        unless: table.get(data.categories, code) == Error(Nil),
        with: CategoryExists,
      )
      Ok([CategoryCreated(code:, title:)])
    },
    ensures: [],
  )
}

fn code_is_not_empty() -> Rule(fn(NewCategory) -> Bool) {
  tazuna.rule(fn(new: NewCategory) { new.code != "" })
}

fn title_is_not_empty() -> Rule(fn(NewCategory) -> Bool) {
  tazuna.rule(fn(new: NewCategory) { new.title != "" })
}

pub fn hide_category() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, String), _step) {
      use found <- table.lookup(data.categories, ask.what, or: NoSuchCategory)
      use <- refuse(unless: found.visible, with: CategoryIsHidden)
      let listed =
        table.filter(data.products, keeping: fn(_sku, product) {
          product.category == ask.what && product.visibility == Listed
        })
      Ok([CategoryHidden(code: ask.what, skus: table.keys(listed))])
    },
    ensures: [no_product_of_a_hidden_category_stays_listed()],
  )
}

fn no_product_of_a_hidden_category_stays_listed() -> Rule(
  fn(Change(Data), Ask(Caller, String), Step) -> Bool,
) {
  tazuna.rule(fn(data: Change(Data), ask: Ask(Caller, String), _step) {
    table.all(data.after.products, satisfying: fn(_sku, product) {
      product.category != ask.what || product.visibility != Listed
    })
  })
}

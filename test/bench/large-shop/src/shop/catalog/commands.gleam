//// The catalog's commands, with the inputs they take and the rejections
//// they give. Only staff edit the catalog.

import shop/caller
import shop/catalog
import shop/catalog/state
import tazuna
import tazuna/table

pub type Rejection {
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
    tax_class: catalog.TaxClass,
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
  TaxClassChange(sku: String, tax_class: catalog.TaxClass)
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

pub fn create_product() -> tazuna.Command(
  catalog.Data,
  state.Event,
  caller.Caller,
  NewProduct,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Staff, []),
    validates: [
      tazuna.rule("sku_is_not_empty", fn(payload: NewProduct) {
        payload.sku != ""
      }),
      tazuna.rule("name_is_not_empty", fn(payload: NewProduct) {
        payload.name != ""
      }),
      tazuna.rule("price_is_positive", fn(payload: NewProduct) {
        payload.price > 0
      }),
      tazuna.rule("weight_is_within_the_carrier_limit", fn(payload: NewProduct) {
        payload.weight_grams >= 1
        && payload.weight_grams <= state.max_weight_grams
      }),
    ],
    decide: fn(
      ctx: tazuna.CommandContext(catalog.Data, caller.Caller, NewProduct),
    ) {
      let p = ctx.payload
      use <- tazuna.require(
        table.get(ctx.data.products, p.sku) == Error(Nil),
        or: ProductExists,
      )
      use <- tazuna.require(
        table.get(ctx.data.categories, p.category) != Error(Nil),
        or: NoSuchCategory,
      )
      Ok([
        state.ProductCreated(
          sku: p.sku,
          name: p.name,
          category: p.category,
          price: p.price,
          tax_class: p.tax_class,
          weight_grams: p.weight_grams,
        ),
      ])
    },
    ensures: [
      tazuna.rule(
        "a_new_product_starts_unlisted",
        fn(after: tazuna.After(catalog.Data, caller.Caller, NewProduct)) {
          case table.get(after.data.products, after.ctx.payload.sku) {
            Ok(found) -> found.visibility == catalog.Unlisted
            Error(Nil) -> False
          }
        },
      ),
    ],
  )
}

/// The product of `sku`, if it exists and is not archived.
fn editable(
  data: catalog.Data,
  sku: String,
  then: fn(catalog.Product) -> Result(List(state.Event), Rejection),
) -> Result(List(state.Event), Rejection) {
  use found <- table.lookup(data.products, sku, or: NoSuchProduct)
  use <- tazuna.require(
    found.visibility != catalog.Archived,
    or: ProductIsArchived,
  )
  then(found)
}

pub fn rename_product() -> tazuna.Command(
  catalog.Data,
  state.Event,
  caller.Caller,
  Rename,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Staff, []),
    validates: [
      tazuna.rule("name_is_not_empty", fn(payload: Rename) {
        payload.name != ""
      }),
    ],
    decide: fn(ctx: tazuna.CommandContext(catalog.Data, caller.Caller, Rename)) {
      let p = ctx.payload
      use _found <- editable(ctx.data, p.sku)
      Ok([
        state.ProductRenamed(
          sku: p.sku,
          name: p.name,
          description: p.description,
        ),
      ])
    },
    ensures: [],
  )
}

pub fn set_price() -> tazuna.Command(
  catalog.Data,
  state.Event,
  caller.Caller,
  NewPrice,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Staff, []),
    validates: [
      tazuna.rule("price_is_positive", fn(payload: NewPrice) {
        payload.price > 0
      }),
      tazuna.rule("compare_at_is_not_negative", fn(payload: NewPrice) {
        payload.compare_at >= 0
      }),
    ],
    decide: fn(
      ctx: tazuna.CommandContext(catalog.Data, caller.Caller, NewPrice),
    ) {
      let p = ctx.payload
      use _found <- editable(ctx.data, p.sku)
      use <- tazuna.require(
        p.compare_at == 0 || p.compare_at > p.price,
        or: CompareAtNotAbovePrice,
      )
      Ok([state.PriceSet(sku: p.sku, price: p.price, compare_at: p.compare_at)])
    },
    ensures: [],
  )
}

pub fn set_tax_class() -> tazuna.Command(
  catalog.Data,
  state.Event,
  caller.Caller,
  TaxClassChange,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Staff, []),
    validates: [],
    decide: fn(
      ctx: tazuna.CommandContext(catalog.Data, caller.Caller, TaxClassChange),
    ) {
      let p = ctx.payload
      use _found <- editable(ctx.data, p.sku)
      Ok([state.TaxClassSet(sku: p.sku, tax_class: p.tax_class)])
    },
    ensures: [],
  )
}

pub fn set_weight() -> tazuna.Command(
  catalog.Data,
  state.Event,
  caller.Caller,
  WeightChange,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Staff, [caller.Warehouse]),
    validates: [
      tazuna.rule(
        "weight_is_within_the_carrier_limit",
        fn(payload: WeightChange) {
          payload.weight_grams >= 1
          && payload.weight_grams <= state.max_weight_grams
        },
      ),
    ],
    decide: fn(
      ctx: tazuna.CommandContext(catalog.Data, caller.Caller, WeightChange),
    ) {
      let p = ctx.payload
      use _found <- editable(ctx.data, p.sku)
      Ok([state.WeightSet(sku: p.sku, weight_grams: p.weight_grams)])
    },
    ensures: [],
  )
}

pub fn move_to_category() -> tazuna.Command(
  catalog.Data,
  state.Event,
  caller.Caller,
  CategoryMove,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Staff, []),
    validates: [],
    decide: fn(
      ctx: tazuna.CommandContext(catalog.Data, caller.Caller, CategoryMove),
    ) {
      let p = ctx.payload
      use found <- editable(ctx.data, p.sku)
      use category <- table.lookup(
        ctx.data.categories,
        p.category,
        or: NoSuchCategory,
      )
      use <- tazuna.require(
        category.visible || found.visibility != catalog.Listed,
        or: CategoryIsHidden,
      )
      Ok([state.ProductMoved(sku: p.sku, category: p.category)])
    },
    ensures: [],
  )
}

pub fn list_product() -> tazuna.Command(
  catalog.Data,
  state.Event,
  caller.Caller,
  String,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Staff, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(catalog.Data, caller.Caller, String)) {
      use found <- editable(ctx.data, ctx.payload)
      use <- tazuna.require(
        found.visibility == catalog.Unlisted,
        or: NotUnlisted,
      )
      use category <- table.lookup(
        ctx.data.categories,
        found.category,
        or: NoSuchCategory,
      )
      use <- tazuna.require(category.visible, or: CategoryIsHidden)
      Ok([state.ProductShown(sku: ctx.payload)])
    },
    ensures: [],
  )
}

pub fn unlist_product() -> tazuna.Command(
  catalog.Data,
  state.Event,
  caller.Caller,
  String,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Staff, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(catalog.Data, caller.Caller, String)) {
      use found <- editable(ctx.data, ctx.payload)
      use <- tazuna.require(found.visibility == catalog.Listed, or: NotListed)
      Ok([state.ProductHidden(sku: ctx.payload)])
    },
    ensures: [],
  )
}

pub fn archive_product() -> tazuna.Command(
  catalog.Data,
  state.Event,
  caller.Caller,
  String,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Staff, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(catalog.Data, caller.Caller, String)) {
      use _found <- editable(ctx.data, ctx.payload)
      Ok([state.ProductRetired(sku: ctx.payload)])
    },
    ensures: [],
  )
}

pub fn create_category() -> tazuna.Command(
  catalog.Data,
  state.Event,
  caller.Caller,
  NewCategory,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Staff, []),
    validates: [
      tazuna.rule("code_is_not_empty", fn(payload: NewCategory) {
        payload.code != ""
      }),
      tazuna.rule("title_is_not_empty", fn(payload: NewCategory) {
        payload.title != ""
      }),
    ],
    decide: fn(
      ctx: tazuna.CommandContext(catalog.Data, caller.Caller, NewCategory),
    ) {
      let p = ctx.payload
      use <- tazuna.require(
        table.get(ctx.data.categories, p.code) == Error(Nil),
        or: CategoryExists,
      )
      Ok([state.CategoryCreated(code: p.code, title: p.title)])
    },
    ensures: [],
  )
}

pub fn hide_category() -> tazuna.Command(
  catalog.Data,
  state.Event,
  caller.Caller,
  String,
  Rejection,
) {
  tazuna.command(
    callers: tazuna.outside(caller.Staff, []),
    validates: [],
    decide: fn(ctx: tazuna.CommandContext(catalog.Data, caller.Caller, String)) {
      use found <- table.lookup(
        ctx.data.categories,
        ctx.payload,
        or: NoSuchCategory,
      )
      use <- tazuna.require(found.visible, or: CategoryIsHidden)
      Ok([state.CategoryHidden(code: ctx.payload)])
    },
    ensures: [
      tazuna.rule(
        "no_product_of_a_hidden_category_stays_listed",
        fn(after: tazuna.After(catalog.Data, caller.Caller, String)) {
          table.all(after.data.products, satisfying: fn(_sku, product) {
            product.category != after.ctx.payload
            || product.visibility != catalog.Listed
          })
        },
      ),
    ],
  )
}

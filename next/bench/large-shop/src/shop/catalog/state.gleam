//// The catalog's data, the events that write them, and the rules they keep.

import tazuna.{type OwnPast, type Rule}
import tazuna/bag.{type Bag}
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

pub type TaxClass {
  StandardRate
  ReducedRate
  Exempt
}

pub type Visibility {
  Unlisted
  Listed
  Archived
}

/// A product by SKU: its text, its price in cents and the price it is
/// compared with on a sale (0 for none), how it is taxed and shipped, and
/// whether customers see it.
pub type Product {
  Product(
    name: String,
    description: String,
    category: String,
    price: Int,
    compare_at: Int,
    tax_class: TaxClass,
    weight_grams: Int,
    visibility: Visibility,
    sold_out: Bool,
    created_at: Instant,
  )
}

pub type Category {
  Category(title: String, visible: Bool)
}

pub type Data {
  Data(products: Table(String, Product), categories: Table(String, Category))
}

pub type Event {
  ProductCreated(
    sku: String,
    name: String,
    category: String,
    price: Int,
    tax_class: TaxClass,
    weight_grams: Int,
    at: Instant,
  )
  ProductRenamed(sku: String, name: String, description: String)
  PriceSet(sku: String, price: Int, compare_at: Int)
  TaxClassSet(sku: String, tax_class: TaxClass)
  WeightSet(sku: String, weight_grams: Int)
  ProductMoved(sku: String, category: String)
  ProductShown(sku: String, price: Int)
  ProductHidden(sku: String)
  ProductRetired(sku: String)
  CategoryCreated(code: String, title: String)
  /// `skus` are the products that customers no longer see.
  CategoryHidden(code: String, skus: Bag(String))
  SoldOut(sku: String)
  SoldAgain(sku: String)
}

pub const max_weight_grams: Int = 30_000

pub fn apply(data: Data, event: Event) -> Data {
  case event {
    ProductCreated(
      sku:,
      name:,
      category:,
      price:,
      tax_class:,
      weight_grams:,
      at:,
    ) -> {
      let new =
        Product(
          name:,
          description: "",
          category:,
          price:,
          compare_at: 0,
          tax_class:,
          weight_grams:,
          visibility: Unlisted,
          sold_out: False,
          created_at: at,
        )
      Data(..data, products: table.insert(data.products, sku, new))
    }
    ProductRenamed(sku:, name:, description:) ->
      update(data, sku, fn(product) { Product(..product, name:, description:) })
    PriceSet(sku:, price:, compare_at:) ->
      update(data, sku, fn(product) { Product(..product, price:, compare_at:) })
    TaxClassSet(sku:, tax_class:) ->
      update(data, sku, fn(product) { Product(..product, tax_class:) })
    WeightSet(sku:, weight_grams:) ->
      update(data, sku, fn(product) { Product(..product, weight_grams:) })
    ProductMoved(sku:, category:) ->
      update(data, sku, fn(product) { Product(..product, category:) })
    ProductShown(sku:, ..) -> set_visibility(data, sku, Listed)
    ProductHidden(sku:) -> set_visibility(data, sku, Unlisted)
    ProductRetired(sku:) -> set_visibility(data, sku, Archived)
    CategoryCreated(code:, title:) -> {
      let new = Category(title:, visible: True)
      Data(..data, categories: table.insert(data.categories, code, new))
    }
    CategoryHidden(code:, ..) ->
      case table.get(data.categories, code) {
        Ok(found) ->
          Data(
            categories: table.insert(
              data.categories,
              code,
              Category(..found, visible: False),
            ),
            products: table.map_values(data.products, with: fn(_sku, product) {
              case product.category == code && product.visibility == Listed {
                True -> Product(..product, visibility: Unlisted)
                False -> product
              }
            }),
          )
        Error(Nil) -> data
      }
    SoldOut(sku:) ->
      update(data, sku, fn(product) { Product(..product, sold_out: True) })
    SoldAgain(sku:) ->
      update(data, sku, fn(product) { Product(..product, sold_out: False) })
  }
}

fn set_visibility(data: Data, sku: String, visibility: Visibility) -> Data {
  update(data, sku, fn(product) { Product(..product, visibility:) })
}

fn update(data: Data, sku: String, change: fn(Product) -> Product) -> Data {
  case table.get(data.products, sku) {
    Ok(found) ->
      Data(..data, products: table.insert(data.products, sku, change(found)))
    Error(Nil) -> data
  }
}

type Always =
  Rule(fn(Data, OwnPast(Event)) -> Bool)

pub fn every_price_is_positive() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.products, satisfying: fn(_sku, product) { product.price > 0 })
  })
}

pub fn every_compare_at_price_is_above_its_price_or_none() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.products, satisfying: fn(_sku, product) {
      product.compare_at == 0 || product.compare_at > product.price
    })
  })
}

pub fn every_weight_is_within_the_carrier_limit() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.products, satisfying: fn(_sku, product) {
      product.weight_grams >= 1 && product.weight_grams <= max_weight_grams
    })
  })
}

pub fn every_product_is_named() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.products, satisfying: fn(_sku, product) {
      product.name != ""
    })
  })
}

pub fn every_product_is_in_a_known_category() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.products, satisfying: fn(_sku, product) {
      table.get(data.categories, product.category) != Error(Nil)
    })
  })
}

pub fn a_listed_product_is_in_a_visible_category() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.products, satisfying: fn(_sku, product) {
      case product.visibility, table.get(data.categories, product.category) {
        Listed, Ok(category) -> category.visible
        Listed, Error(Nil) -> False
        _, _ -> True
      }
    })
  })
}

pub fn every_category_has_a_title() -> Always {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.categories, satisfying: fn(_code, category) {
      category.title != ""
    })
  })
}

//// The events that write the catalog's data, and the rules the data keep.

import shop/catalog
import shop/inventory
import tazuna
import tazuna/table

pub type Event {
  ProductCreated(
    sku: String,
    name: String,
    category: String,
    price: Int,
    tax_class: catalog.TaxClass,
    weight_grams: Int,
  )
  ProductRenamed(sku: String, name: String, description: String)
  PriceSet(sku: String, price: Int, compare_at: Int)
  TaxClassSet(sku: String, tax_class: catalog.TaxClass)
  WeightSet(sku: String, weight_grams: Int)
  ProductMoved(sku: String, category: String)
  ProductShown(sku: String)
  ProductHidden(sku: String)
  ProductRetired(sku: String)
  CategoryCreated(code: String, title: String)
  CategoryHidden(code: String)
  AvailabilityNews(news: inventory.AvailabilityEvent)
}

pub const max_weight_grams: Int = 30_000

pub fn apply(
  ctx: tazuna.ApplyContext(catalog.Data),
  event: Event,
) -> catalog.Data {
  let data = ctx.data
  case event {
    ProductCreated(sku:, name:, category:, price:, tax_class:, weight_grams:) ->
      catalog.Data(
        ..data,
        products: table.insert(
          data.products,
          sku,
          catalog.Product(
            name:,
            description: "",
            category:,
            price:,
            compare_at: 0,
            tax_class:,
            weight_grams:,
            visibility: catalog.Unlisted,
            sold_out: False,
            created_at: ctx.now,
          ),
        ),
      )
    ProductRenamed(sku:, name:, description:) ->
      update(data, sku, fn(product) {
        catalog.Product(..product, name:, description:)
      })
    PriceSet(sku:, price:, compare_at:) ->
      update(data, sku, fn(product) {
        catalog.Product(..product, price:, compare_at:)
      })
    TaxClassSet(sku:, tax_class:) ->
      update(data, sku, fn(product) { catalog.Product(..product, tax_class:) })
    WeightSet(sku:, weight_grams:) ->
      update(data, sku, fn(product) {
        catalog.Product(..product, weight_grams:)
      })
    ProductMoved(sku:, category:) ->
      update(data, sku, fn(product) { catalog.Product(..product, category:) })
    ProductShown(sku:) -> set_visibility(data, sku, catalog.Listed)
    ProductHidden(sku:) -> set_visibility(data, sku, catalog.Unlisted)
    ProductRetired(sku:) -> set_visibility(data, sku, catalog.Archived)
    CategoryCreated(code:, title:) ->
      catalog.Data(
        ..data,
        categories: table.insert(
          data.categories,
          code,
          catalog.Category(title:, visible: True),
        ),
      )
    CategoryHidden(code:) ->
      case table.get(data.categories, code) {
        Ok(found) ->
          catalog.Data(
            categories: table.insert(
              data.categories,
              code,
              catalog.Category(..found, visible: False),
            ),
            products: table.map_values(data.products, with: fn(_sku, product) {
              case product.category == code, product.visibility {
                True, catalog.Listed ->
                  catalog.Product(..product, visibility: catalog.Unlisted)
                _, _ -> product
              }
            }),
          )
        Error(Nil) -> data
      }
    AvailabilityNews(news: inventory.OutOfStock(sku:)) ->
      update(data, sku, fn(product) {
        catalog.Product(..product, sold_out: True)
      })
    AvailabilityNews(news: inventory.BackInStock(sku:)) ->
      update(data, sku, fn(product) {
        catalog.Product(..product, sold_out: False)
      })
  }
}

fn set_visibility(
  data: catalog.Data,
  sku: String,
  visibility: catalog.Visibility,
) -> catalog.Data {
  update(data, sku, fn(product) { catalog.Product(..product, visibility:) })
}

fn update(
  data: catalog.Data,
  sku: String,
  change: fn(catalog.Product) -> catalog.Product,
) -> catalog.Data {
  case table.get(data.products, sku) {
    Ok(found) ->
      catalog.Data(
        ..data,
        products: table.insert(data.products, sku, change(found)),
      )
    Error(Nil) -> data
  }
}

pub fn invariants() -> List(tazuna.Rule(catalog.Data)) {
  [
    tazuna.rule("every_price_is_positive", fn(data: catalog.Data) {
      table.all(data.products, satisfying: fn(_sku, product) {
        product.price > 0
      })
    }),
    tazuna.rule(
      "every_compare_at_price_is_above_its_price_or_none",
      fn(data: catalog.Data) {
        table.all(data.products, satisfying: fn(_sku, product) {
          product.compare_at == 0 || product.compare_at > product.price
        })
      },
    ),
    tazuna.rule(
      "every_weight_is_within_the_carrier_limit",
      fn(data: catalog.Data) {
        table.all(data.products, satisfying: fn(_sku, product) {
          product.weight_grams >= 1 && product.weight_grams <= max_weight_grams
        })
      },
    ),
    tazuna.rule("every_product_is_named", fn(data: catalog.Data) {
      table.all(data.products, satisfying: fn(_sku, product) {
        product.name != ""
      })
    }),
    tazuna.rule("every_product_is_in_a_known_category", fn(data: catalog.Data) {
      table.all(data.products, satisfying: fn(_sku, product) {
        table.get(data.categories, product.category) != Error(Nil)
      })
    }),
    tazuna.rule(
      "a_listed_product_is_in_a_visible_category",
      fn(data: catalog.Data) {
        table.all(data.products, satisfying: fn(_sku, product) {
          case
            product.visibility,
            table.get(data.categories, product.category)
          {
            catalog.Listed, Ok(category) -> category.visible
            catalog.Listed, Error(Nil) -> False
            _, _ -> True
          }
        })
      },
    ),
    tazuna.rule("every_category_has_a_title", fn(data: catalog.Data) {
      table.all(data.categories, satisfying: fn(_code, category) {
        category.title != ""
      })
    }),
  ]
}

//// Catalog: staff describe, price and list the products the shop sells.

import shop/catalog.{
  PriceChanged, ProductArchived, ProductDelisted, ProductListed,
}
import shop/catalog/commands
import shop/catalog/queries
import shop/catalog/state.{
  type Data, type Event, CategoryHidden, Data, PriceSet, ProductHidden,
  ProductRetired, ProductShown, SoldAgain, SoldOut,
}
import shop/inventory.{type AvailabilityEvent, BackInStock, OutOfStock}
import tazuna.{type Input, type Output, type Service, NoLimit}
import tazuna/bag
import tazuna/table

pub fn service() -> Service {
  tazuna.service(
    "catalog",
    start: Data(products: table.new(), categories: table.new()),
    apply: state.apply,
    inputs: [
      commands.create_product(),
      commands.rename_product(),
      commands.set_price(),
      commands.set_tax_class(),
      commands.set_weight(),
      commands.move_to_category(),
      commands.list_product(),
      commands.unlist_product(),
      commands.archive_product(),
      commands.create_category(),
      commands.hide_category(),
      queries.product(),
      queries.listed_price(),
      queries.listed_in_category(),
      hear_availability(),
    ],
    outputs: [tell_prices(), tell_products()],
    always: [
      state.every_price_is_positive(),
      state.every_compare_at_price_is_above_its_price_or_none(),
      state.every_weight_is_within_the_carrier_limit(),
      state.every_product_is_named(),
      state.every_product_is_in_a_known_category(),
      state.a_listed_product_is_in_a_visible_category(),
      state.every_category_has_a_title(),
    ],
    deadlines: [],
    own_deadlines: [],
  )
}

fn hear_availability() -> Input(Data, Event) {
  tazuna.on_message(
    from: inventory.availability_events(),
    late_by: NoLimit,
    events: fn(_data, news: AvailabilityEvent, _step) {
      case news {
        OutOfStock(sku:) -> [SoldOut(sku:)]
        BackInStock(sku:) -> [SoldAgain(sku:)]
      }
    },
  )
}

fn tell_prices() -> Output(Data, Event) {
  tazuna.send(
    to: catalog.price_events(),
    messages: fn(event) {
      bag.from_list(case event {
        PriceSet(sku:, price:, ..) -> [PriceChanged(sku:, price:)]
        _ -> []
      })
    },
    promises: [],
  )
}

fn tell_products() -> Output(Data, Event) {
  tazuna.send(
    to: catalog.product_events(),
    messages: fn(event) {
      case event {
        ProductShown(sku:, price:) ->
          bag.from_list([ProductListed(sku:, price:)])
        ProductHidden(sku:) -> bag.from_list([ProductDelisted(sku:)])
        ProductRetired(sku:) -> bag.from_list([ProductArchived(sku:)])
        CategoryHidden(skus:, ..) -> bag.map(skus, with: ProductDelisted)
        _ -> bag.from_list([])
      }
    },
    promises: [],
  )
}

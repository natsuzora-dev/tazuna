//// The catalog: the products the shop sells, their prices, and day-long
//// sales. Staff edit it, and everyone reads prices from it.

import gleam/option.{type Option, None, Some}
import shop/catalog.{type PriceChanged, PriceChanged}
import shop/shared.{type Caller, Customer, Staff, refuse}
import tazuna.{
  type Ask, type Change, type Deadline, type Input, type Output, type OwnPast,
  type Past, type Row, type Rule, type Service, type Step, AtMost,
}
import tazuna/bag
import tazuna/duration
import tazuna/instant.{type Instant}
import tazuna/string
import tazuna/table.{type Table}

/// Products by SKU, and the sales by SKU.
pub type Data {
  Data(products: Table(String, Product), sales: Table(String, Sale))
}

pub type Product {
  Product(name: String, price: Int, active: Bool)
}

/// The percentage off, and when it ends.
pub type Sale {
  Sale(percent: Int, ends: Instant)
}

pub type Event {
  ProductAdded(sku: String, name: String, price: Int)
  PriceSet(sku: String, price: Int)
  ProductRetired(sku: String)
  SaleStarted(sku: String, percent: Int, ends: Instant)
  SaleEnded(sku: String, ends: Instant)
}

pub type Refusal {
  DuplicateSku
  UnknownSku
  Retired
  AlreadyOnSale
  StillOnSale
}

pub fn service() -> Service {
  tazuna.service(
    "catalog",
    start: Data(products: table.new(), sales: table.new()),
    apply: apply,
    inputs: [
      add_product(),
      change_price(),
      retire_product(),
      start_sale(),
      end_sale(),
      price_of(),
    ],
    outputs: [tell_prices()],
    always: [
      every_price_is_positive(),
      every_product_has_a_name(),
      every_sale_is_1_to_90_percent_off(),
      every_sale_is_of_a_product_sold(),
      each_sale_started_runs_or_is_over(),
      a_sale_that_ended_is_gone(),
    ],
    deadlines: [],
    own_deadlines: [a_sale_ends_within_a_day()],
  )
}

fn apply(data: Data, event: Event) -> Data {
  case event {
    ProductAdded(sku:, name:, price:) -> {
      let new = Product(name:, price:, active: True)
      Data(..data, products: table.insert(data.products, sku, new))
    }
    PriceSet(sku:, price:) ->
      update(data, sku, fn(product) { Product(..product, price:) })
    ProductRetired(sku:) ->
      update(data, sku, fn(product) { Product(..product, active: False) })
    SaleStarted(sku:, percent:, ends:) ->
      Data(..data, sales: table.insert(data.sales, sku, Sale(percent:, ends:)))
    SaleEnded(sku:, ..) -> Data(..data, sales: table.delete(data.sales, sku))
  }
}

fn update(data: Data, sku: String, with: fn(Product) -> Product) -> Data {
  case table.get(data.products, sku) {
    Ok(product) ->
      Data(..data, products: table.insert(data.products, sku, with(product)))
    Error(Nil) -> data
  }
}

// Inputs

pub type NewProduct {
  NewProduct(sku: String, name: String, price: Int)
}

fn add_product() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [
      sku_has_3_to_12_characters(),
      name_is_not_empty(),
      a_first_price_is_positive(),
    ],
    events: fn(data: Data, ask: Ask(Caller, NewProduct), _step) {
      let NewProduct(sku:, name:, price:) = ask.what
      use <- refuse(
        unless: table.get(data.products, sku) == Error(Nil),
        with: DuplicateSku,
      )
      Ok([ProductAdded(sku:, name:, price:)])
    },
    ensures: [the_product_is_on_sale_at_its_price()],
  )
}

fn sku_has_3_to_12_characters() -> Rule(fn(NewProduct) -> Bool) {
  tazuna.rule(fn(new: NewProduct) {
    string.length(new.sku) >= 3 && string.length(new.sku) <= 12
  })
}

fn name_is_not_empty() -> Rule(fn(NewProduct) -> Bool) {
  tazuna.rule(fn(new: NewProduct) { new.name != "" })
}

fn a_first_price_is_positive() -> Rule(fn(NewProduct) -> Bool) {
  tazuna.rule(fn(new: NewProduct) { new.price > 0 })
}

fn the_product_is_on_sale_at_its_price() -> Rule(
  fn(Change(Data), Ask(Caller, NewProduct), Step) -> Bool,
) {
  tazuna.rule(fn(data: Change(Data), ask: Ask(Caller, NewProduct), _step) {
    let NewProduct(sku:, name:, price:) = ask.what
    table.get(data.after.products, sku)
    == Ok(Product(name:, price:, active: True))
  })
}

pub type NewPrice {
  NewPrice(sku: String, price: Int)
}

fn change_price() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [price_is_positive()],
    events: fn(data: Data, ask: Ask(Caller, NewPrice), _step) {
      let NewPrice(sku:, price:) = ask.what
      use product <- table.lookup(data.products, sku, or: UnknownSku)
      use <- refuse(unless: product.active, with: Retired)
      Ok([PriceSet(sku:, price:)])
    },
    ensures: [the_new_price_holds()],
  )
}

fn price_is_positive() -> Rule(fn(NewPrice) -> Bool) {
  tazuna.rule(fn(new: NewPrice) { new.price > 0 })
}

fn the_new_price_holds() -> Rule(
  fn(Change(Data), Ask(Caller, NewPrice), Step) -> Bool,
) {
  tazuna.rule(fn(data: Change(Data), ask: Ask(Caller, NewPrice), _step) {
    case table.get(data.after.products, ask.what.sku) {
      Ok(product) -> product.price == ask.what.price
      Error(Nil) -> False
    }
  })
}

fn retire_product() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, String), _step) {
      let sku = ask.what
      use product <- table.lookup(data.products, sku, or: UnknownSku)
      use <- refuse(unless: product.active, with: Retired)
      use <- refuse(
        unless: table.get(data.sales, sku) == Error(Nil),
        with: StillOnSale,
      )
      Ok([ProductRetired(sku:)])
    },
    ensures: [the_product_is_no_longer_sold()],
  )
}

fn the_product_is_no_longer_sold() -> Rule(
  fn(Change(Data), Ask(Caller, String), Step) -> Bool,
) {
  tazuna.rule(fn(data: Change(Data), ask: Ask(Caller, String), _step) {
    case table.get(data.after.products, ask.what) {
      Ok(product) -> !product.active
      Error(Nil) -> False
    }
  })
}

pub type NewSale {
  NewSale(sku: String, percent: Int)
}

fn start_sale() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [between_1_and_90_percent_off()],
    events: fn(data: Data, ask: Ask(Caller, NewSale), step: Step) {
      let NewSale(sku:, percent:) = ask.what
      use product <- table.lookup(data.products, sku, or: UnknownSku)
      use <- refuse(unless: product.active, with: Retired)
      use <- refuse(
        unless: table.get(data.sales, sku) == Error(Nil),
        with: AlreadyOnSale,
      )
      let ends = instant.add(step.now, duration.hours(24))
      Ok([SaleStarted(sku:, percent:, ends:)])
    },
    ensures: [the_sale_runs()],
  )
}

fn between_1_and_90_percent_off() -> Rule(fn(NewSale) -> Bool) {
  tazuna.rule(fn(new: NewSale) { new.percent >= 1 && new.percent <= 90 })
}

fn the_sale_runs() -> Rule(fn(Change(Data), Ask(Caller, NewSale), Step) -> Bool) {
  tazuna.rule(fn(data: Change(Data), ask: Ask(Caller, NewSale), _step) {
    case table.get(data.after.sales, ask.what.sku) {
      Ok(sale) -> sale.percent == ask.what.percent
      Error(Nil) -> False
    }
  })
}

fn end_sale() -> Input(Data, Event) {
  tazuna.on_timer(
    rows: fn(data: Data) { data.sales },
    due: fn(sale: Sale) { Some(sale.ends) },
    late_by: AtMost(duration.milliseconds(0)),
    events: fn(_data, row: Row(String, Sale), _step) {
      [SaleEnded(sku: row.key, ends: row.value.ends)]
    },
  )
}

/// The price a customer pays today, in cents, for a product still sold.
fn price_of() -> Input(Data, Event) {
  tazuna.on_query(
    allows: fn(ask) { ask.who == Customer || ask.who == Staff },
    requires: [],
    result: fn(data: Data, ask: Ask(Caller, String), _now) -> Option(Int) {
      case table.get(data.products, ask.what), table.get(data.sales, ask.what) {
        Ok(product), Ok(sale) if product.active ->
          Some(product.price * { 100 - sale.percent } / 100)
        Ok(product), Error(Nil) if product.active -> Some(product.price)
        _, _ -> None
      }
    },
  )
}

// Outputs

fn tell_prices() -> Output(Data, Event) {
  tazuna.send(
    to: catalog.price_changes(),
    messages: fn(event) {
      bag.from_list(case event {
        ProductAdded(sku:, price:, ..) | PriceSet(sku:, price:) -> [
          PriceChanged(sku:, price:),
        ]
        ProductRetired(..) | SaleStarted(..) | SaleEnded(..) -> []
      })
    },
    promises: [every_price_told_is_positive()],
  )
}

fn every_price_told_is_positive() -> Rule(
  fn(PriceChanged, Instant, Past) -> Bool,
) {
  tazuna.rule(fn(told: PriceChanged, _sent_at, _past) { told.price > 0 })
}

// Always

fn every_price_is_positive() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.products, satisfying: fn(_sku, product) { product.price > 0 })
  })
}

fn every_product_has_a_name() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.products, satisfying: fn(_sku, product) {
      product.name != ""
    })
  })
}

fn every_sale_is_1_to_90_percent_off() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.sales, satisfying: fn(_sku, sale) {
      sale.percent >= 1 && sale.percent <= 90
    })
  })
}

fn every_sale_is_of_a_product_sold() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.sales, satisfying: fn(sku, _sale) {
      case table.get(data.products, sku) {
        Ok(product) -> product.active
        Error(Nil) -> False
      }
    })
  })
}

fn each_sale_started_runs_or_is_over() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    bag.all(own.events, satisfying: fn(event) {
      case event.message {
        SaleStarted(sku:, percent:, ends:) ->
          ends == instant.add(event.at, duration.hours(24))
          && {
            table.get(data.sales, sku) == Ok(Sale(percent:, ends:))
            || has_ended(own, sku, ends)
          }
        _ -> True
      }
    })
  })
}

fn a_sale_that_ended_is_gone() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    bag.all(own.events, satisfying: fn(event) {
      case event.message {
        SaleEnded(sku:, ends:) ->
          !instant.is_after(ends, event.at)
          && case table.get(data.sales, sku) {
            Ok(sale) -> sale.ends != ends
            Error(Nil) -> True
          }
        _ -> True
      }
    })
  })
}

fn has_ended(own: OwnPast(Event), sku: String, ends: Instant) -> Bool {
  bag.any(own.events, satisfying: fn(event) {
    event.message == SaleEnded(sku:, ends:)
  })
}

// Deadlines

fn a_sale_ends_within_a_day() -> Deadline(OwnPast(Event)) {
  tazuna.deadline(
    after: tazuna.own_events(),
    by: fn(event, at) {
      case event {
        SaleStarted(..) -> Some(instant.add(at, duration.hours(24)))
        _ -> None
      }
    },
    done: fn(event, own) {
      case event {
        SaleStarted(sku:, ends:, ..) -> has_ended(own, sku, ends)
        _ -> True
      }
    },
  )
}

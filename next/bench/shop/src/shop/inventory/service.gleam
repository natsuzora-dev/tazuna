//// Inventory: stock on hand per SKU. A placed order reserves all of its lines
//// or none; a cancelled order gives its reservation back; the warehouse picks
//// reserved orders. Staff hear when a SKU runs low.

import gleam/option.{type Option, None, Some}
import shop/inventory.{Reserved, Unavailable}
import shop/mailer.{Mail}
import shop/orders.{type OrderCancelled, type OrderPlaced}
import shop/shared.{type Caller, type Line, Staff, Warehouse}
import tazuna.{
  type Ask, type Change, type Id, type Input, type Output, type OwnPast,
  type Rule, type Service, type Step, NoLimit,
}
import tazuna/bag.{type Bag}
import tazuna/table.{type Table}

/// What is on hand per SKU, and the lines each order holds.
pub type Data {
  Data(stock: Table(String, Stock), reservations: Table(Id, Bag(Line)))
}

pub type Stock {
  Stock(units: Int, level: Level)
}

pub type Level {
  Plenty
  Low
}

const low_mark: Int = 5

pub type Event {
  Restocked(sku: String, quantity: Int)
  StockReserved(order: Id, lines: Bag(Line))
  StockRefused(order: Id, missing: Bag(String))
  DuplicateArrival(order: Id)
  StockReleased(order: Id, lines: Bag(Line))
  Picked(order: Id)
  RanLow(skus: Bag(String))
}

pub type Refusal {
  NotReserved
}

pub fn service() -> Service {
  tazuna.service(
    "inventory",
    start: Data(stock: table.new(), reservations: table.new()),
    apply: apply,
    inputs: [restock(), pick(), hear_placed(), hear_cancelled(), stock_level()],
    outputs: [tell_reservations(), mail_staff()],
    always: [
      stock_is_never_negative(),
      every_reservation_holds_a_line(),
      every_reserved_quantity_is_positive(),
      low_means_under_the_mark(),
      an_order_holds_its_lines_until_released_or_picked(),
      an_arriving_order_is_answered_at_once(),
    ],
    deadlines: [],
    own_deadlines: [],
  )
}

fn apply(data: Data, event: Event) -> Data {
  case event {
    Restocked(sku:, quantity:) -> {
      let units = on_hand(data, sku) + quantity
      Data(..data, stock: table.insert(data.stock, sku, stock_of(units)))
    }
    StockReserved(order:, lines:) ->
      Data(
        stock: take(data.stock, lines),
        reservations: table.insert(data.reservations, order, lines),
      )
    StockReleased(order:, lines:) ->
      Data(
        stock: table.map_values(data.stock, with: fn(sku, stock) {
          stock_of(stock.units + wanted(lines, sku))
        }),
        reservations: table.delete(data.reservations, order),
      )
    Picked(order:) ->
      Data(..data, reservations: table.delete(data.reservations, order))
    StockRefused(..) | DuplicateArrival(..) | RanLow(..) -> data
  }
}

fn stock_of(units: Int) -> Stock {
  Stock(units:, level: case units < low_mark {
    True -> Low
    False -> Plenty
  })
}

fn on_hand(data: Data, sku: String) -> Int {
  case table.get(data.stock, sku) {
    Ok(stock) -> stock.units
    Error(Nil) -> 0
  }
}

fn take(stock: Table(String, Stock), lines: Bag(Line)) -> Table(String, Stock) {
  table.map_values(stock, with: fn(sku, stock) {
    stock_of(stock.units - wanted(lines, sku))
  })
}

/// Units of the SKU across the lines, which may name it more than once.
fn wanted(lines: Bag(Line), sku: String) -> Int {
  bag.sum(
    bag.filter(lines, keeping: fn(line) { line.sku == sku }),
    of: fn(line) { line.quantity },
  )
}

// Inputs

pub type Restock {
  Restock(sku: String, quantity: Int)
}

fn restock() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff || ask.who == Warehouse },
    requires: [sku_is_given(), units_are_1_to_1000()],
    events: fn(data: Data, ask: Ask(Caller, Restock), _step) -> Result(
      List(Event),
      Refusal,
    ) {
      let Restock(sku:, quantity:) = ask.what
      let is_new = table.get(data.stock, sku) == Error(Nil)
      Ok(case is_new && quantity < low_mark {
        True -> [Restocked(sku:, quantity:), RanLow(bag.from_list([sku]))]
        False -> [Restocked(sku:, quantity:)]
      })
    },
    ensures: [the_units_are_on_hand()],
  )
}

fn sku_is_given() -> Rule(fn(Restock) -> Bool) {
  tazuna.rule(fn(new: Restock) { new.sku != "" })
}

fn units_are_1_to_1000() -> Rule(fn(Restock) -> Bool) {
  tazuna.rule(fn(new: Restock) { new.quantity >= 1 && new.quantity <= 1000 })
}

fn the_units_are_on_hand() -> Rule(
  fn(Change(Data), Ask(Caller, Restock), Step) -> Bool,
) {
  tazuna.rule(fn(data: Change(Data), ask: Ask(Caller, Restock), _step) {
    on_hand(data.after, ask.what.sku)
    == on_hand(data.before, ask.what.sku) + ask.what.quantity
  })
}

/// The warehouse takes a reserved order off the shelves to pack it.
fn pick() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Warehouse },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), _step) {
      use _lines <- table.lookup(data.reservations, ask.what, or: NotReserved)
      Ok([Picked(order: ask.what)])
    },
    ensures: [the_order_no_longer_holds_stock()],
  )
}

fn the_order_no_longer_holds_stock() -> Rule(
  fn(Change(Data), Ask(Caller, Id), Step) -> Bool,
) {
  tazuna.rule(fn(data: Change(Data), ask: Ask(Caller, Id), _step) {
    table.get(data.after.reservations, ask.what) == Error(Nil)
  })
}

/// Reserves every line of the order, or refuses it with the SKUs that are
/// short.
fn hear_placed() -> Input(Data, Event) {
  tazuna.on_message(
    from: orders.placed(),
    late_by: NoLimit,
    events: fn(data: Data, placed: OrderPlaced, _step) {
      let short = missing(data, placed.lines)
      let low = running_low(data.stock, placed.lines)
      case table.get(data.reservations, placed.order), bag.size(short) == 0 {
        Ok(_), _ -> [DuplicateArrival(order: placed.order)]
        Error(Nil), False -> [StockRefused(placed.order, missing: short)]
        Error(Nil), True ->
          case bag.size(low) == 0 {
            True -> [StockReserved(placed.order, placed.lines)]
            False -> [StockReserved(placed.order, placed.lines), RanLow(low)]
          }
      }
    },
  )
}

fn missing(data: Data, lines: Bag(Line)) -> Bag(String) {
  bag.map(
    bag.filter(lines, keeping: fn(line) {
      on_hand(data, line.sku) < wanted(lines, line.sku)
    }),
    with: fn(line) { line.sku },
  )
}

/// The SKUs that are low once the lines are taken, and are not yet.
fn running_low(stock: Table(String, Stock), lines: Bag(Line)) -> Bag(String) {
  table.keys(
    table.filter(stock, keeping: fn(sku, stock) {
      stock.level == Plenty && stock.units - wanted(lines, sku) < low_mark
    }),
  )
}

fn hear_cancelled() -> Input(Data, Event) {
  tazuna.on_message(
    from: orders.cancelled(),
    late_by: NoLimit,
    events: fn(data: Data, cancelled: OrderCancelled, _step) {
      case table.get(data.reservations, cancelled.order) {
        Ok(lines) -> [StockReleased(cancelled.order, lines)]
        Error(Nil) -> []
      }
    },
  )
}

fn stock_level() -> Input(Data, Event) {
  tazuna.on_query(
    allows: fn(ask) { ask.who == Staff || ask.who == Warehouse },
    requires: [],
    result: fn(data: Data, ask: Ask(Caller, String), _now) -> Option(Int) {
      case table.get(data.stock, ask.what) {
        Ok(stock) -> Some(stock.units)
        Error(Nil) -> None
      }
    },
  )
}

// Outputs

fn tell_reservations() -> Output(Data, Event) {
  tazuna.send(
    to: inventory.reservations(),
    messages: fn(event) {
      bag.from_list(case event {
        StockReserved(order:, ..) -> [Reserved(order:)]
        StockRefused(order:, missing:) -> [Unavailable(order:, missing:)]
        _ -> []
      })
    },
    promises: [],
  )
}

fn mail_staff() -> Output(Data, Event) {
  tazuna.send(
    to: mailer.stock_mails(),
    messages: fn(event) {
      case event {
        RanLow(skus:) ->
          bag.map(skus, with: fn(sku) {
            Mail(
              to: "stock@shop.example",
              subject: "Low stock: " <> sku,
              body: "Reorder " <> sku <> " soon.",
            )
          })
        _ -> bag.from_list([])
      }
    },
    promises: [],
  )
}

// Always

fn stock_is_never_negative() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.stock, satisfying: fn(_sku, stock) { stock.units >= 0 })
  })
}

fn every_reservation_holds_a_line() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.reservations, satisfying: fn(_order, lines) {
      bag.size(lines) >= 1
    })
  })
}

fn every_reserved_quantity_is_positive() -> Rule(
  fn(Data, OwnPast(Event)) -> Bool,
) {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.reservations, satisfying: fn(_order, lines) {
      bag.all(lines, satisfying: fn(line) { line.quantity > 0 })
    })
  })
}

fn low_means_under_the_mark() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.stock, satisfying: fn(_sku, stock) {
      case stock.level {
        Low -> stock.units < low_mark
        Plenty -> True
      }
    })
  })
}

fn an_order_holds_its_lines_until_released_or_picked() -> Rule(
  fn(Data, OwnPast(Event)) -> Bool,
) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    bag.all(own.events, satisfying: fn(event) {
      case event.message {
        StockReserved(order:, lines:) ->
          table.get(data.reservations, order) == Ok(lines)
          || bag.any(own.events, satisfying: fn(later) {
            case later.message {
              StockReleased(order: it, ..) | Picked(order: it) -> it == order
              _ -> False
            }
          })
        _ -> True
      }
    })
  })
}

fn an_arriving_order_is_answered_at_once() -> Rule(
  fn(Data, OwnPast(Event)) -> Bool,
) {
  tazuna.rule(fn(_data: Data, own: OwnPast(Event)) {
    bag.all(tazuna.heard(own, orders.placed()), satisfying: fn(heard) {
      bag.any(own.events, satisfying: fn(event) {
        case event.message {
          StockReserved(order:, ..)
          | StockRefused(order:, ..)
          | DuplicateArrival(order:) -> order == heard.message.order
          _ -> False
        }
      })
    })
  })
}

//// Inventory: staff bring units in, and inventory holds them for orders.

import gleam/option.{None, Some}
import shop_spec/caller.{type Caller, Staff}
import shop_spec/inventory_contract.{StockHeld, StockShort}
import shop_spec/orders_contract.{
  type Line, type OrderMessage, Cancelled, Confirmed, PaymentDue, Placed,
}
import tazuna.{
  type Ask, type Deadline, type Id, type Input, type Output, type OwnPast,
  type Rule, type Service, AtMost,
}
import tazuna/bag.{type Bag}
import tazuna/duration
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

pub type Data {
  Data(stock: Table(String, Int), orders: Table(Id, Standing))
}

/// A closed order stays. Its messages may arrive twice and in any order, and
/// `Placed` must not hold units for it again.
pub type Standing {
  Holding(lines: Bag(Line))
  Closed
}

pub type Event {
  Restocked(sku: String, units: Int)
  Held(order: Id, lines: Bag(Line))
  Short(order: Id)
  Sold(order: Id)
  Released(order: Id, lines: Bag(Line))
  Skipped(order: Id)
}

pub type Delivery {
  Delivery(sku: String, units: Int)
}

pub fn service() -> Service {
  tazuna.service(
    "inventory",
    start: Data(stock: table.new(), orders: table.new()),
    apply: apply,
    inputs: [restock(), hear_orders()],
    outputs: [tell_others()],
    always: [
      no_stock_is_negative(),
      no_confirmed_order_loses_its_units(),
      held_units_can_be_put_back(),
      units_are_held_until_orders_decides(),
      a_decided_order_is_closed(),
    ],
    deadlines: [],
    own_deadlines: [no_units_are_held_after_17_minutes()],
  )
}

fn apply(data: Data, event: Event) -> Data {
  let closed = fn(order) { table.insert(data.orders, order, Closed) }
  case event {
    Restocked(sku:, units:) -> {
      let stock = table.insert(data.stock, sku, units_of(data, sku) + units)
      Data(..data, stock:)
    }
    Held(order:, lines:) -> {
      let stock =
        table.map_values(data.stock, with: fn(sku, units) {
          units - wanted(lines, sku)
        })
      Data(stock:, orders: table.insert(data.orders, order, Holding(lines:)))
    }
    Released(order:, lines:) -> {
      let stock =
        table.map_values(data.stock, with: fn(sku, units) {
          units + wanted(lines, sku)
        })
      Data(stock:, orders: closed(order))
    }
    Short(order:) | Sold(order:) | Skipped(order:) ->
      Data(..data, orders: closed(order))
  }
}

fn units_of(data: Data, sku: String) -> Int {
  case table.get(data.stock, sku) {
    Ok(units) -> units
    Error(Nil) -> 0
  }
}

fn wanted(lines: Bag(Line), sku: String) -> Int {
  lines
  |> bag.filter(keeping: fn(line) { line.sku == sku })
  |> bag.sum(of: fn(line) { line.quantity })
}

fn restock() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [sku_is_not_empty(), units_are_positive()],
    events: fn(_data, ask: Ask(Caller, Delivery), _step) -> Result(
      List(Event),
      Nil,
    ) {
      Ok([Restocked(sku: ask.what.sku, units: ask.what.units)])
    },
    ensures: [],
  )
}

fn sku_is_not_empty() -> Rule(fn(Delivery) -> Bool) {
  tazuna.rule(fn(delivery: Delivery) { delivery.sku != "" })
}

fn units_are_positive() -> Rule(fn(Delivery) -> Bool) {
  tazuna.rule(fn(delivery: Delivery) { delivery.units > 0 })
}

fn hear_orders() -> Input(Data, Event) {
  tazuna.on_message(
    from: orders_contract.order_messages(),
    late_by: AtMost(duration.minutes(1)),
    events: fn(data: Data, message: OrderMessage, _step) {
      case message, table.get(data.orders, message.order) {
        Placed(order:, lines:), Error(Nil) ->
          case
            bag.all(lines, satisfying: fn(line) {
              wanted(lines, line.sku) <= units_of(data, line.sku)
            })
          {
            True -> [Held(order:, lines:)]
            False -> [Short(order:)]
          }
        Confirmed(order:), Ok(Holding(..)) -> [Sold(order:)]
        Cancelled(order:), Ok(Holding(lines:)) -> [Released(order:, lines:)]
        Confirmed(order:), Error(Nil) | Cancelled(order:), Error(Nil) -> [
          Skipped(order:),
        ]
        PaymentDue(..), _ | _, Ok(_) -> []
      }
    },
  )
}

fn tell_others() -> Output(Data, Event) {
  tazuna.send(
    to: inventory_contract.stock_messages(),
    messages: fn(event) {
      bag.from_list(case event {
        Held(order:, ..) -> [StockHeld(order:)]
        Short(order:) -> [StockShort(order:)]
        Restocked(..) | Sold(..) | Released(..) | Skipped(..) -> []
      })
    },
    promises: [],
  )
}

fn no_stock_is_negative() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _past) {
    table.all(data.stock, satisfying: fn(_sku, units) { units >= 0 })
  })
}

fn no_confirmed_order_loses_its_units() -> Rule(
  fn(Data, OwnPast(Event)) -> Bool,
) {
  tazuna.rule(fn(_data, past: OwnPast(Event)) {
    bag.all(past.events, satisfying: fn(event) {
      case event.message {
        Released(order:, ..) ->
          !orders_contract.was_sent(past.shared, Confirmed(order:))
        _ -> True
      }
    })
  })
}

/// Orders decides in 16 minutes, and its message may take one.
fn no_units_are_held_after_17_minutes() -> Deadline(OwnPast(Event)) {
  tazuna.deadline(
    after: orders_contract.order_messages(),
    by: fn(message: OrderMessage, sent_at: Instant) {
      case message {
        Placed(..) -> Some(instant.add(sent_at, duration.minutes(17)))
        PaymentDue(..) | Confirmed(..) | Cancelled(..) -> None
      }
    },
    done: fn(placed: OrderMessage, past: OwnPast(Event)) {
      !was_held(past, placed.order) || was_sold_or_released(past, placed.order)
    },
  )
}

fn was_held(past: OwnPast(Event), order: Id) -> Bool {
  bag.any(past.events, satisfying: fn(event) {
    case event.message {
      Held(order: held, ..) -> held == order
      _ -> False
    }
  })
}

fn was_sold_or_released(past: OwnPast(Event), order: Id) -> Bool {
  bag.any(past.events, satisfying: fn(event) {
    case event.message {
      Sold(order: ended) | Released(order: ended, ..) -> ended == order
      _ -> False
    }
  })
}

/// `no_stock_is_negative` rests on this.
fn held_units_can_be_put_back() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _past) {
    table.all(data.orders, satisfying: fn(_order, standing) {
      case standing {
        Holding(lines:) ->
          bag.all(lines, satisfying: fn(line) {
            line.quantity > 0 && table.get(data.stock, line.sku) != Error(Nil)
          })
        Closed -> True
      }
    })
  })
}

/// The deadline rests on this, and `no_confirmed_order_loses_its_units`.
fn units_are_held_until_orders_decides() -> Rule(
  fn(Data, OwnPast(Event)) -> Bool,
) {
  tazuna.rule(fn(data: Data, past: OwnPast(Event)) {
    bag.all(past.events, satisfying: fn(event) {
      case event.message {
        Held(order:, lines:) ->
          table.get(data.orders, order) == Ok(Holding(lines:))
          || was_sold_or_released(past, order)
        Released(order:, ..) ->
          orders_contract.was_sent(past.shared, Cancelled(order:))
        _ -> True
      }
    })
  })
}

/// The deadline rests on this.
fn a_decided_order_is_closed() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, past: OwnPast(Event)) {
    bag.all(
      tazuna.heard(past, orders_contract.order_messages()),
      satisfying: fn(heard) {
        case heard.message {
          Confirmed(order:) | Cancelled(order:) ->
            table.get(data.orders, order) == Ok(Closed)
          Placed(..) | PaymentDue(..) -> True
        }
      },
    )
  })
}

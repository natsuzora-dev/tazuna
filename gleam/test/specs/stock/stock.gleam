//// One command with many lines: the event holds the list, so `events` always
//// returns a list whose length the code writes.

import gleam/list
import specs/stock/topics.{Reserved}
import tazuna.{
  type Ask, type Id, type Input, type Output, type OwnPast, type Rule,
  type Service, type Step,
}
import tazuna/bag
import tazuna/table.{type Table}

pub type Data {
  /// How many of each item are left, and who holds what.
  Data(left: Table(Id, Int), orders: Table(Id, List(Line)))
}

pub type Line {
  Line(item: Id, amount: Int)
}

pub type Event {
  Delivered(lines: List(Line))
  OrderTaken(order: Id, lines: List(Line))
}

pub type Caller {
  Shop
}

pub type Refusal {
  NotEnough
}

pub fn service() -> Service {
  tazuna.service(
    "stock",
    start: Data(left: table.new(), orders: table.new()),
    apply: apply,
    inputs: [deliver(), order()],
    outputs: [tell_reserved()],
    always: [
      never_less_than_nothing(),
      no_order_holds_less_than_one(),
      each_order_taken_is_held(),
      each_item_told_of_has_a_row(),
      left_is_what_came_less_what_went(),
      what_is_told_adds_up(),
    ],
    deadlines: [],
    own_deadlines: [],
  )
}

fn apply(data: Data, event: Event) -> Data {
  case event {
    Delivered(lines:) -> {
      let new = table.from_list(list.map(lines, fn(line) { #(line.item, 0) }))
      let all = table.merge(new, data.left)
      let left =
        table.map_values(all, fn(item, left) { left + amount_of(lines, item) })
      Data(..data, left:)
    }
    OrderTaken(order:, lines:) -> {
      let left =
        table.map_values(data.left, fn(item, left) {
          left - amount_of(lines, item)
        })
      Data(left:, orders: table.insert(data.orders, order, lines))
    }
  }
}

fn lines_of(event: Event) -> List(Line) {
  case event {
    Delivered(lines:) | OrderTaken(lines:, ..) -> lines
  }
}

fn amount_of(lines: List(Line), item: Id) -> Int {
  bag.sum(bag.from_list(lines), of: fn(line) {
    case line.item == item {
      True -> line.amount
      False -> 0
    }
  })
}

// Inputs

fn deliver() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Shop },
    requires: [no_amount_below_one()],
    events: fn(_data, ask: Ask(Caller, List(Line)), _step) -> Result(
      List(Event),
      Refusal,
    ) {
      Ok([Delivered(ask.what)])
    },
    ensures: [],
  )
}

fn no_amount_below_one() -> Rule(fn(List(Line)) -> Bool) {
  tazuna.rule(fn(lines) { list.all(lines, fn(line: Line) { line.amount >= 1 }) })
}

fn order() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Shop },
    requires: [no_amount_below_one()],
    events: fn(data: Data, ask: Ask(Caller, List(Line)), step: Step) {
      let is_enough =
        list.all(ask.what, fn(line) {
          case table.get(data.left, line.item) {
            Ok(left) -> left >= amount_of(ask.what, line.item)
            Error(Nil) -> False
          }
        })
      case is_enough {
        True -> Ok([OrderTaken(tazuna.new_id(step, "order"), ask.what)])
        False -> Error(NotEnough)
      }
    },
    ensures: [],
  )
}

// Outputs

fn tell_reserved() -> Output(Data, Event) {
  tazuna.send(
    to: topics.reservations(),
    messages: fn(event) {
      case event {
        OrderTaken(order:, lines:) ->
          bag.map(bag.from_list(lines), fn(line) {
            Reserved(order:, item: line.item, amount: line.amount)
          })
        Delivered(..) -> bag.from_list([])
      }
    },
    promises: [],
  )
}

// Always

fn never_less_than_nothing() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.left, satisfying: fn(_item, left) { left >= 0 })
  })
}

fn no_order_holds_less_than_one() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.orders, satisfying: fn(_order, lines) {
      list.all(lines, fn(line: Line) { line.amount >= 1 })
    })
  })
}

fn each_order_taken_is_held() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    bag.all(own.events, satisfying: fn(event) {
      case event.message {
        OrderTaken(order:, lines:) -> table.get(data.orders, order) == Ok(lines)
        Delivered(..) -> True
      }
    })
  })
}

fn each_item_told_of_has_a_row() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    bag.all(own.events, satisfying: fn(event) {
      list.all(lines_of(event.message), fn(line: Line) {
        table.get(data.left, line.item) != Error(Nil)
      })
    })
  })
}

fn left_is_what_came_less_what_went() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    table.all(data.left, satisfying: fn(item, left) {
      let came =
        bag.sum(own.events, of: fn(event) {
          case event.message {
            Delivered(lines:) -> amount_of(lines, item)
            OrderTaken(..) -> 0
          }
        })
      let went =
        bag.sum(own.events, of: fn(event) {
          case event.message {
            Delivered(..) -> 0
            OrderTaken(lines:, ..) -> amount_of(lines, item)
          }
        })
      left == came - went
    })
  })
}

/// Of each item of an order, the messages have as many as its lines.
fn what_is_told_adds_up() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(_data, own: OwnPast(Event)) {
    let told = tazuna.history(own.shared, topics.reservations())
    bag.all(own.events, satisfying: fn(event) {
      case event.message {
        OrderTaken(order:, lines:) ->
          list.all(lines, fn(line: Line) {
            amount_of(lines, line.item)
            == bag.sum(told, of: fn(sent) {
              case
                sent.message.order == order && sent.message.item == line.item
              {
                True -> sent.message.amount
                False -> 0
              }
            })
          })
        Delivered(..) -> True
      }
    })
  })
}

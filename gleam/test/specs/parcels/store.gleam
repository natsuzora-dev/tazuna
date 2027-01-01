//// Pieces that come and go in lists, which may name one item twice: what is left of
//// each item, and how many pieces there are in all.

import gleam/list
import tazuna.{
  type Ask, type Id, type Input, type OwnPast, type Rule, type Service,
  type Step,
}
import tazuna/bag
import tazuna/table.{type Table}

pub type Data {
  Data(left: Table(Id, Int))
}

pub type Line {
  Line(item: Id, amount: Int)
}

pub type Event {
  Listed(item: Id)
  Came(lines: List(Line))
  Went(lines: List(Line))
}

pub type Caller {
  Clerk
}

pub type Refusal {
  NoSuchItem
  NotEnough
}

pub fn service() -> Service {
  tazuna.service(
    "store",
    start: Data(left: table.new()),
    apply: apply,
    inputs: [name_item(), bring(), send()],
    outputs: [],
    always: [
      never_below_zero(),
      each_item_told_of_is_there(),
      left_is_what_came_less_what_went(),
      all_that_is_left_is_all_that_came_less_all_that_went(),
    ],
    deadlines: [],
    own_deadlines: [],
  )
}

fn apply(data: Data, event: Event) -> Data {
  case event {
    Listed(item:) -> Data(left: table.insert(data.left, item, 0))
    Came(lines:) ->
      Data(
        left: table.map_values(data.left, fn(item, left) {
          left + amount_of(lines, item)
        }),
      )
    Went(lines:) ->
      Data(
        left: table.map_values(data.left, fn(item, left) {
          left - amount_of(lines, item)
        }),
      )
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

fn pieces(lines: List(Line)) -> Int {
  bag.sum(bag.from_list(lines), of: fn(line) { line.amount })
}

fn name_item() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Clerk },
    requires: [],
    events: fn(_data: Data, _ask: Ask(Caller, Nil), step: Step) -> Result(
      List(Event),
      Refusal,
    ) {
      Ok([Listed(tazuna.new_id(step, "item"))])
    },
    ensures: [],
  )
}

fn bring() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Clerk },
    requires: [some_of_each()],
    events: fn(data: Data, ask: Ask(Caller, List(Line)), _step) {
      case are_there(data, ask.what) {
        True -> Ok([Came(ask.what)])
        False -> Error(NoSuchItem)
      }
    },
    ensures: [],
  )
}

fn send() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Clerk },
    requires: [some_of_each()],
    events: fn(data: Data, ask: Ask(Caller, List(Line)), _step) {
      let is_enough =
        list.all(ask.what, fn(line: Line) {
          case table.get(data.left, line.item) {
            Ok(left) -> left >= amount_of(ask.what, line.item)
            Error(Nil) -> False
          }
        })
      case is_enough {
        True -> Ok([Went(ask.what)])
        False -> Error(NotEnough)
      }
    },
    ensures: [],
  )
}

fn are_there(data: Data, lines: List(Line)) -> Bool {
  list.all(lines, fn(line: Line) {
    table.get(data.left, line.item) != Error(Nil)
  })
}

fn some_of_each() -> Rule(fn(List(Line)) -> Bool) {
  tazuna.rule(fn(lines) { list.all(lines, fn(line: Line) { line.amount >= 1 }) })
}

fn never_below_zero() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.left, satisfying: fn(_item, left) { left >= 0 })
  })
}

fn each_item_told_of_is_there() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    bag.all(own.events, satisfying: fn(event) {
      case event.message {
        Listed(item:) -> table.get(data.left, item) != Error(Nil)
        Came(lines:) | Went(lines:) -> are_there(data, lines)
      }
    })
  })
}

fn left_is_what_came_less_what_went() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    table.all(data.left, satisfying: fn(item, left) {
      left
      == bag.sum(own.events, of: fn(event) {
        case event.message {
          Listed(..) -> 0
          Came(lines:) -> amount_of(lines, item)
          Went(lines:) -> 0 - amount_of(lines, item)
        }
      })
    })
  })
}

fn all_that_is_left_is_all_that_came_less_all_that_went() -> Rule(
  fn(Data, OwnPast(Event)) -> Bool,
) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    bag.sum(table.values(data.left), of: fn(left) { left })
    == bag.sum(own.events, of: fn(event) {
      case event.message {
        Listed(..) -> 0
        Came(lines:) -> pieces(lines)
        Went(lines:) -> 0 - pieces(lines)
      }
    })
  })
}

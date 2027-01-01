//// What was taken for each order and given back of it: a row held against sums
//// over the past, a total against the rows and against the past, and both
//// counted.

import tazuna.{
  type Ask, type Change, type Id, type Input, type OwnPast, type Rule,
  type Service, type Timed,
}
import tazuna/bag.{type Bag}
import tazuna/table.{type Table}

pub type Data {
  Data(rows: Table(Id, Row), all_back: Int)
}

pub type Row {
  Row(taken: Int, back: Int)
}

pub type Event {
  Taken(order: Id, amount: Int)
  Refunded(order: Id, amount: Int)
}

pub type Caller {
  Clerk
}

pub type Money {
  Money(order: Id, amount: Int)
}

pub type Refusal {
  NoSuchOrder
  TakenBefore
  TooMany
  MoreThanTaken
}

const most = 5

pub fn service() -> Service {
  tazuna.service(
    "till",
    start: Data(rows: table.new(), all_back: 0),
    apply: apply,
    inputs: [take(), refund()],
    outputs: [],
    always: [
      a_row_says_what_was_taken_and_given_back(),
      each_order_told_of_has_a_row(),
      the_total_is_that_of_the_rows(),
      the_total_is_that_of_the_past(),
      as_many_rows_as_were_taken(),
      at_most_so_many_orders(),
      an_order_is_taken_once(),
      never_more_back_than_taken(),
      the_past_gives_no_more_back_than_it_took(),
    ],
    deadlines: [],
    own_deadlines: [],
  )
}

fn apply(data: Data, event: Event) -> Data {
  case event {
    Taken(order:, amount:) ->
      Data(
        ..data,
        rows: table.insert(data.rows, order, Row(taken: amount, back: 0)),
      )
    // An order that has a row.
    Refunded(order:, amount:) ->
      case table.get(data.rows, order) {
        Ok(row) ->
          Data(
            rows: table.insert(
              data.rows,
              order,
              Row(..row, back: row.back + amount),
            ),
            all_back: data.all_back + amount,
          )
        Error(Nil) -> data
      }
  }
}

// Inputs

fn take() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Clerk },
    requires: [the_amount_is_above_zero()],
    events: fn(data: Data, ask: Ask(Caller, Money), _step) {
      case table.get(data.rows, ask.what.order) {
        Ok(_) -> Error(TakenBefore)
        Error(Nil) ->
          case table.size(data.rows) < most {
            True -> Ok([Taken(ask.what.order, ask.what.amount)])
            False -> Error(TooMany)
          }
      }
    },
    ensures: [there_is_one_row_more()],
  )
}

fn refund() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Clerk },
    requires: [the_amount_is_above_zero()],
    events: fn(data: Data, ask: Ask(Caller, Money), _step) {
      case table.get(data.rows, ask.what.order) {
        Ok(row) if row.back + ask.what.amount <= row.taken ->
          Ok([Refunded(ask.what.order, ask.what.amount)])
        Ok(_) -> Error(MoreThanTaken)
        Error(Nil) -> Error(NoSuchOrder)
      }
    },
    ensures: [],
  )
}

fn the_amount_is_above_zero() -> Rule(fn(Money) -> Bool) {
  tazuna.rule(fn(money: Money) { money.amount > 0 })
}

fn there_is_one_row_more() -> Rule(
  fn(Change(Data), Ask(Caller, Money), tazuna.Step) -> Bool,
) {
  tazuna.rule(fn(data: Change(Data), _ask, _step) {
    table.size(data.after.rows) == table.size(data.before.rows) + 1
  })
}

// Rules

fn taken_for(events: Bag(Timed(Event)), order: Id) -> Int {
  bag.sum(events, of: fn(event) {
    case event.message {
      Taken(order: this, amount:) if this == order -> amount
      _ -> 0
    }
  })
}

fn given_back(events: Bag(Timed(Event)), order: Id) -> Int {
  bag.sum(events, of: fn(event) {
    case event.message {
      Refunded(order: this, amount:) if this == order -> amount
      _ -> 0
    }
  })
}

fn a_row_says_what_was_taken_and_given_back() -> Rule(
  fn(Data, OwnPast(Event)) -> Bool,
) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    table.all(data.rows, satisfying: fn(order, row) {
      row.taken == taken_for(own.events, order)
      && row.back == given_back(own.events, order)
    })
  })
}

fn each_order_told_of_has_a_row() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    bag.all(own.events, satisfying: fn(event) {
      case event.message {
        Taken(order:, ..) | Refunded(order:, ..) ->
          table.get(data.rows, order) != Error(Nil)
      }
    })
  })
}

fn the_total_is_that_of_the_rows() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) {
    data.all_back == bag.sum(table.values(data.rows), of: fn(row) { row.back })
  })
}

fn the_total_is_that_of_the_past() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    data.all_back
    == bag.sum(own.events, of: fn(event) {
      case event.message {
        Refunded(amount:, ..) -> amount
        _ -> 0
      }
    })
  })
}

fn as_many_rows_as_were_taken() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    table.size(data.rows)
    == bag.count(own.events, where: fn(event) {
      case event.message {
        Taken(..) -> True
        _ -> False
      }
    })
  })
}

fn at_most_so_many_orders() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) { table.size(data.rows) <= most })
}

fn an_order_is_taken_once() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(_data, own: OwnPast(Event)) {
    bag.all(own.events, satisfying: fn(event) {
      case event.message {
        Taken(order:, ..) ->
          bag.count(own.events, where: fn(other) {
            case other.message {
              Taken(order: this, ..) -> this == order
              _ -> False
            }
          })
          == 1
        _ -> True
      }
    })
  })
}

fn never_more_back_than_taken() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.rows, satisfying: fn(_order, row) { row.back <= row.taken })
  })
}

fn the_past_gives_no_more_back_than_it_took() -> Rule(
  fn(Data, OwnPast(Event)) -> Bool,
) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    table.all(data.rows, satisfying: fn(order, _row) {
      given_back(own.events, order) <= taken_for(own.events, order)
    })
  })
}

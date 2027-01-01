//// A price by the begun minute, and a length below zero: a car may leave
//// before the time that was announced.

import gleam/option.{type Option, None, Some}
import tazuna.{
  type Ask, type Id, type Input, type OwnPast, type Rule, type Service,
  type Step,
}
import tazuna/bag
import tazuna/duration
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

pub type Data {
  Data(stays: Table(Id, Stay))
}

pub type Stay {
  Stay(since: Instant, until: Instant, bill: Option(Bill))
}

/// `over` is the whole minutes after the announced time, below zero before it.
pub type Bill {
  Bill(left: Instant, cents: Int, over: Int)
}

pub type Event {
  Entered(stay: Id, since: Instant, until: Instant)
  Left(stay: Id, bill: Bill)
}

pub type Caller {
  Driver
}

pub type Refusal {
  NotHere
}

const cents_a_minute = 20

pub fn service() -> Service {
  tazuna.service(
    "garage",
    start: Data(stays: table.new()),
    apply: apply,
    inputs: [enter(), leave()],
    outputs: [],
    always: [
      a_car_came_when_its_stay_says(),
      each_begun_minute_is_paid(),
      less_than_a_minute_off_is_on_time(),
    ],
    deadlines: [],
    own_deadlines: [],
  )
}

fn apply(data: Data, event: Event) -> Data {
  case event {
    Entered(stay:, since:, until:) -> {
      let new = Stay(since:, until:, bill: None)
      Data(stays: table.insert(data.stays, stay, new))
    }
    Left(stay:, bill:) ->
      case table.get(data.stays, stay) {
        Ok(row) -> {
          let gone = Stay(..row, bill: Some(bill))
          Data(stays: table.insert(data.stays, stay, gone))
        }
        Error(Nil) -> data
      }
  }
}

fn enter() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(_ask: Ask(Caller, Int)) { True },
    requires: [the_minutes_are_above_zero()],
    events: fn(_data, ask: Ask(Caller, Int), step: Step) -> Result(
      List(Event),
      Refusal,
    ) {
      let until = instant.add(step.now, duration.minutes(ask.what))
      Ok([Entered(tazuna.new_id(step, "stay"), step.now, until)])
    },
    ensures: [],
  )
}

fn the_minutes_are_above_zero() -> Rule(fn(Int) -> Bool) {
  tazuna.rule(fn(minutes: Int) { minutes > 0 })
}

fn leave() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(_ask: Ask(Caller, Id)) { True },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), step: Step) {
      case table.get(data.stays, ask.what) {
        Ok(Stay(since:, until:, bill: None)) -> {
          let minute = duration.minutes(1)
          let length = instant.diff(from: since, to: step.now)
          let rounded_up = duration.add(length, duration.milliseconds(59_999))
          let begun = duration.divide(rounded_up, by: minute)
          let over = instant.diff(from: until, to: step.now)
          let over = duration.divide(over, by: minute)
          Ok([Left(ask.what, Bill(step.now, begun * cents_a_minute, over))])
        }
        _ -> Error(NotHere)
      }
    },
    ensures: [],
  )
}

fn a_car_came_when_its_stay_says() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    table.all(data.stays, satisfying: fn(_stay, row) {
      bag.any(own.events, satisfying: fn(event) { event.at == row.since })
    })
  })
}

fn each_begun_minute_is_paid() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.stays, satisfying: fn(_stay, row) {
      case row.bill {
        None -> True
        Some(bill) -> {
          let length = instant.diff(from: row.since, to: bill.left)
          let length = duration.divide(length, by: duration.milliseconds(1))
          let paid = bill.cents * 60_000
          paid >= length * cents_a_minute
          && paid < { length + 60_000 } * cents_a_minute
        }
      }
    })
  })
}

fn less_than_a_minute_off_is_on_time() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.stays, satisfying: fn(_stay, row) {
      case row.bill {
        None -> True
        Some(bill) -> {
          let first = instant.add(row.until, duration.minutes(-1))
          let last = instant.add(row.until, duration.minutes(1))
          let is_on_time =
            instant.is_after(bill.left, first)
            && instant.is_before(bill.left, last)
          { bill.over == 0 } == is_on_time
        }
      }
    })
  })
}

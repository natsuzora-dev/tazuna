//// Two rows that meet: a stay around another one, not only one that begins or
//// ends in it.

import tazuna.{type Ask, type Id, type Input, type OwnPast, type Rule, type Step}
import tazuna/table.{type Table}

pub type Stay {
  Stay(room: Id, from: Int, until: Int)
}

pub type Data {
  Data(stays: Table(Id, Stay))
}

pub type Event {
  Booked(id: Id, stay: Stay)
  Dropped(id: Id)
}

pub type Caller {
  Guest
}

pub type Refusal {
  Taken
  Unknown
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(
    services: [
      tazuna.service(
        "rooms",
        start: Data(stays: table.new()),
        apply: fn(data: Data, event: Event) {
          case event {
            Booked(id:, stay:) -> Data(table.insert(data.stays, id, stay))
            Dropped(id:) -> Data(table.delete(data.stays, id))
          }
        },
        inputs: [book(), drop()],
        outputs: [],
        always: [one_stay_at_a_time()],
        deadlines: [],
        own_deadlines: [],
      ),
    ],
    externals: [],
  )
}

pub fn small() -> tazuna.Model {
  tazuna.model(at_most: 3, except: [], values: [])
}

fn meet(one: Stay, other: Stay) -> Bool {
  one.room == other.room && one.from < other.until && other.from < one.until
}

fn is_in(stay: Stay, day: Int) -> Bool {
  stay.from <= day && day < stay.until
}

fn starts_or_ends_in(new: Stay, old: Stay) -> Bool {
  new.room == old.room && { is_in(old, new.from) || is_in(old, new.until - 1) }
}

fn clash(new: Stay, old: Stay) -> Bool {
  starts_or_ends_in(new, old) || meet(new, old)
}

fn book() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(_ask: Ask(Caller, Stay)) { True },
    requires: [it_ends_after_it_begins()],
    events: fn(data: Data, ask: Ask(Caller, Stay), step: Step) {
      case table.any(data.stays, fn(_id, old) { clash(ask.what, old) }) {
        True -> Error(Taken)
        False -> Ok([Booked(tazuna.new_id(step, "stay"), ask.what)])
      }
    },
    ensures: [],
  )
}

fn it_ends_after_it_begins() -> Rule(fn(Stay) -> Bool) {
  tazuna.rule(fn(stay: Stay) { stay.from >= 0 && stay.from < stay.until })
}

fn drop() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(_ask: Ask(Caller, Id)) { True },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), _step) {
      case table.get(data.stays, ask.what) {
        Ok(_) -> Ok([Dropped(ask.what)])
        Error(Nil) -> Error(Unknown)
      }
    },
    ensures: [],
  )
}

fn one_stay_at_a_time() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.stays, fn(id, one) {
      table.all(data.stays, fn(other_id, other) {
        id == other_id || !meet(one, other)
      })
    })
  })
}

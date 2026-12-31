//// One command makes many equal things. Nothing that comes out tells them
//// apart, but one of them is kept in front, and boxes are tied in pairs.

import gleam/option.{type Option, None, Some}
import tazuna.{type Ask, type Id, type Input, type Service, type Step}
import tazuna/table.{type Table}

pub type Data {
  Data(boxes: Table(Id, Box), front: Option(Id))
}

pub type Box {
  Alone
  TiedTo(Id)
}

pub type Event {
  Packed(box: Id)
  Tied(box: Id, to: Id)
  Opened(box: Id)
}

pub type Caller {
  Packer
}

pub type Refusal {
  /// The box in front, to say which one it is.
  NotInFront(front: Option(Id))
}

pub fn service() -> Service {
  tazuna.service(
    "packing",
    start: Data(boxes: table.new(), front: None),
    apply: apply,
    inputs: [pack(), tie(), open(), front(), tied_to()],
    outputs: [],
    always: [],
    deadlines: [],
    own_deadlines: [],
  )
}

fn apply(data: Data, event: Event) -> Data {
  case event {
    Packed(box:) ->
      Data(
        boxes: table.insert(data.boxes, box, Alone),
        front: option.or(data.front, Some(box)),
      )
    Tied(box:, to:) ->
      Data(
        ..data,
        boxes: table.insert(
          table.insert(data.boxes, box, TiedTo(to)),
          to,
          TiedTo(box),
        ),
      )
    Opened(box:) ->
      Data(
        boxes: table.delete(data.boxes, box),
        front: case data.front == Some(box) {
          True -> None
          False -> data.front
        },
      )
  }
}

fn pack() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask: Ask(Caller, Nil)) { ask.who == Packer },
    requires: [],
    events: fn(_data: Data, _ask, step: Step) -> Result(List(Event), Refusal) {
      Ok([
        Packed(tazuna.new_id(step, "a")),
        Packed(tazuna.new_id(step, "b")),
        Packed(tazuna.new_id(step, "c")),
        Packed(tazuna.new_id(step, "d")),
        Packed(tazuna.new_id(step, "e")),
        Packed(tazuna.new_id(step, "f")),
        Packed(tazuna.new_id(step, "g")),
        Packed(tazuna.new_id(step, "h")),
        Packed(tazuna.new_id(step, "i")),
        Packed(tazuna.new_id(step, "j")),
      ])
    },
    ensures: [],
  )
}

fn tie() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask: Ask(Caller, Nil)) { ask.who == Packer },
    requires: [],
    events: fn(_data: Data, _ask, step: Step) -> Result(List(Event), Refusal) {
      Ok([
        Tied(tazuna.new_id(step, "a"), to: tazuna.new_id(step, "b")),
        Tied(tazuna.new_id(step, "c"), to: tazuna.new_id(step, "d")),
        Tied(tazuna.new_id(step, "e"), to: tazuna.new_id(step, "f")),
        Tied(tazuna.new_id(step, "g"), to: tazuna.new_id(step, "h")),
        Tied(tazuna.new_id(step, "i"), to: tazuna.new_id(step, "j")),
      ])
    },
    ensures: [],
  )
}

fn open() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Packer },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), _step) {
      case data.front == Some(ask.what) {
        True -> Ok([Opened(ask.what)])
        False -> Error(NotInFront(data.front))
      }
    },
    ensures: [],
  )
}

fn front() -> Input(Data, Event) {
  tazuna.on_query(
    allows: fn(ask: Ask(Caller, Nil)) { ask.who == Packer },
    requires: [],
    result: fn(data: Data, _ask, _now) { data.front },
  )
}

fn tied_to() -> Input(Data, Event) {
  tazuna.on_query(
    allows: fn(ask) { ask.who == Packer },
    requires: [],
    result: fn(data: Data, ask: Ask(Caller, Id), _now) {
      table.get(data.boxes, ask.what)
    },
  )
}

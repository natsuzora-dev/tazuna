//// A service whose traces have every line and every kind of value of format 2.
//// Frozen once a release reads that format, with the trace in traces/.

import gleam/option.{type Option, None, Some}
import tazuna.{
  type Ask, type Id, type Input, type Output, type Row, type Rule, type Service,
  type Step, type Topic, AtMost,
}
import tazuna/bag.{type Bag}
import tazuna/date.{type Date}
import tazuna/duration.{type Duration}
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

pub type Data {
  Data(notes: Table(Id, Note), last: Option(Id))
}

pub type Note {
  Note(
    day: Date,
    at: Instant,
    lasts: Duration,
    amounts: Bag(Int),
    names: Table(String, Bool),
    big: Int,
    text: String,
    maybe: Option(Int),
    pair: #(Int, String),
    items: List(Result(Nil, Id)),
  )
}

pub type Event {
  Noted(note: Id, what: Note)
  Dropped(note: Id)
}

pub type Caller {
  User
  Robot
}

pub type Refusal {
  NotThere(note: Id)
}

pub type Drop {
  Drop(note: Id, sure: Bool)
}

fn wishes() -> Topic(Note) {
  tazuna.topic()
}

fn news() -> Topic(Event) {
  tazuna.topic()
}

pub fn spec() -> tazuna.Spec {
  tazuna.spec(services: [notes()], externals: [
    tazuna.external(
      "desk",
      inputs: [tazuna.receives(from: news())],
      outputs: [tazuna.sends(to: wishes(), promises: [])],
      deadlines: [],
    ),
  ])
}

fn notes() -> Service {
  tazuna.service(
    "notes",
    start: Data(notes: table.new(), last: None),
    apply: apply,
    inputs: [keep(), drop(), last(), hear_wish(), fade()],
    outputs: [tell()],
    always: [],
    deadlines: [],
    own_deadlines: [],
  )
}

fn apply(data: Data, event: Event) -> Data {
  case event {
    Noted(note:, what:) ->
      Data(notes: table.insert(data.notes, note, what), last: Some(note))
    Dropped(note:) -> Data(..data, notes: table.delete(data.notes, note))
  }
}

fn keep() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == User },
    requires: [],
    events: fn(_data: Data, ask: Ask(Caller, Note), step: Step) -> Result(
      List(Event),
      Refusal,
    ) {
      Ok([Noted(tazuna.new_id(step, "note"), ask.what)])
    },
    ensures: [],
  )
}

fn drop() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == User },
    requires: [is_sure()],
    events: fn(data: Data, ask: Ask(Caller, Drop), _step) {
      case table.get(data.notes, ask.what.note) {
        Ok(_) -> Ok([Dropped(ask.what.note)])
        Error(Nil) -> Error(NotThere(ask.what.note))
      }
    },
    ensures: [],
  )
}

fn is_sure() -> Rule(fn(Drop) -> Bool) {
  tazuna.rule(fn(asked: Drop) { asked.sure })
}

fn last() -> Input(Data, Event) {
  tazuna.on_query(
    allows: fn(ask: Ask(Caller, Nil)) { ask.who == User },
    requires: [],
    result: fn(data: Data, _ask, _now) { data.last },
  )
}

fn hear_wish() -> Input(Data, Event) {
  tazuna.on_message(
    from: wishes(),
    late_by: AtMost(duration.minutes(1)),
    events: fn(data: Data, what: Note, step: Step) {
      case table.size(data.notes) == 0 {
        True -> [Noted(tazuna.new_id(step, "note"), what)]
        False -> []
      }
    },
  )
}

fn fade() -> Input(Data, Event) {
  tazuna.on_timer(
    rows: fn(data: Data) { data.notes },
    due: fn(note: Note) { Some(instant.add(note.at, note.lasts)) },
    late_by: AtMost(duration.minutes(1)),
    events: fn(_data, row: Row(Id, Note), _step) { [Dropped(row.key)] },
  )
}

fn tell() -> Output(Data, Event) {
  tazuna.send(
    to: news(),
    messages: fn(event) { bag.from_list([event]) },
    promises: [],
  )
}

//// The tazuna language: what services do, what they tell each other, and what must hold.
////
//// Lean gives a spec its meaning, so the bodies here only let a spec
//// compile; Gleam never runs them.

import gleam/option.{type Option}
import tazuna/bag.{type Bag}
import tazuna/date.{type Date}
import tazuna/duration.{type Duration}
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

// Named and not imported: a spec's modules are read with all that they import.

/// What `gleam run -m tazuna -- <command>` runs: tazuna itself, and no part of a spec.
@external(erlang, "tazuna@internal@launch", "main")
pub fn main() -> Nil

// What the functions of a spec are given

/// Names one thing, and is unique in the whole spec. Two ids are equal or not, never earlier or later.
pub type Id

/// What a step makes new ids from.
pub type Fresh

/// The moment of an input that may make new things.
pub type Step {
  Step(now: Instant, fresh: Fresh)
}

/// The data before and after a command, for `ensures`.
pub type Change(data) {
  Change(before: data, after: data)
}

/// What came with a command or a query: who asks, and for what.
pub type Ask(caller, payload) {
  Ask(who: caller, what: payload)
}

/// One row of a table.
pub type Row(key, value) {
  Row(key: key, value: value)
}

/// What was sent so far, by anyone. Only rules are given it.
/// It has no clock: what must happen in time is a deadline.
pub type Past

/// The past as one service has it. Nobody else may rest on it.
pub type OwnPast(event) {
  OwnPast(shared: Past, events: Bag(Timed(event)))
}

/// A message or an event, and when it was sent or happened.
pub type Timed(message) {
  Timed(message: message, at: Instant)
}

/// The longest wait: until a message arrives, or until a timer that is due fires.
pub type Delay {
  AtMost(Duration)
  NoLimit
}

/// The id that this step makes under this label. The same step and label give the same id.
pub fn new_id(_step: Step, _label: String) -> Id {
  panic as "tazuna's functions run only in the engine"
}

// What passes between parties

/// Messages that one party sends and any other may hear.
pub type Topic(message)

/// The function that returns the topic names it: each call of that function gives the same topic.
pub fn topic() -> Topic(message) {
  panic as "tazuna's functions run only in the engine"
}

/// The service's own events, for the `after` of its own deadlines.
pub fn own_events() -> Topic(event) {
  panic as "tazuna's functions run only in the engine"
}

// What must hold

/// Something that must be true of what `check` is given. The place of the rule decides what that is.
pub type Rule(check)

/// Something that must be done by a certain time.
pub type Deadline(past)

/// The function that returns the rule names it.
pub fn rule(_holds: check) -> Rule(check) {
  panic as "tazuna's functions run only in the engine"
}

/// After a message on `after`, `done` must be true at the instant that `by` gives. It is judged once, then.
/// `by` gets the message and when it was sent. With `None` nothing is owed for this message.
pub fn deadline(
  after _after: Topic(message),
  by _by: fn(message, Instant) -> Option(Instant),
  done _done: fn(message, past) -> Bool,
) -> Deadline(past) {
  panic as "tazuna's functions run only in the engine"
}

/// All that was sent on the topic in earlier steps, and the other messages of the same step.
/// So no rule can depend on an order inside a step.
pub fn history(_past: Past, _topic: Topic(message)) -> Bag(Timed(message)) {
  panic as "tazuna's functions run only in the engine"
}

/// Those of `history` that have reached this service, each once.
pub fn heard(
  _own: OwnPast(event),
  _topic: Topic(message),
) -> Bag(Timed(message)) {
  panic as "tazuna's functions run only in the engine"
}

// Inputs

/// Something that a service reacts to. The function that returns it names it.
pub type Input(data, event)

/// Someone asks the service to do something.
///
/// `allows` says who may ask, `requires` what a valid ask looks like, `events` what then happens or why it is refused, and `ensures` what must be true afterwards.
pub fn on_command(
  allows _allows: fn(Ask(caller, payload)) -> Bool,
  requires _requires: List(Rule(fn(payload) -> Bool)),
  events _events: fn(data, Ask(caller, payload), Step) ->
    Result(List(event), refusal),
  ensures _ensures: List(
    Rule(fn(Change(data), Ask(caller, payload), Step) -> Bool),
  ),
) -> Input(data, event) {
  panic as "tazuna's functions run only in the engine"
}

/// Someone asks the service for an answer, which changes nothing.
pub fn on_query(
  allows _allows: fn(Ask(caller, payload)) -> Bool,
  requires _requires: List(Rule(fn(payload) -> Bool)),
  result _result: fn(data, Ask(caller, payload), Instant) -> result,
) -> Input(data, event) {
  panic as "tazuna's functions run only in the engine"
}

/// A message arrives. With `AtMost` it arrives at least once and at most this long after it was sent; with `NoLimit` perhaps never.
///
/// It may arrive more than once, and each arrival reaches `events`. Messages arrive in any order, across topics too.
pub fn on_message(
  from _from: Topic(message),
  late_by _late_by: Delay,
  events _events: fn(data, message, Step) -> List(event),
) -> Input(data, event) {
  panic as "tazuna's functions run only in the engine"
}

/// Something becomes due. It fires for each of the `rows` whose `due` gives an instant that has come, at most `late_by` after it.
pub fn on_timer(
  rows _rows: fn(data) -> Table(key, row),
  due _due: fn(row) -> Option(Instant),
  late_by _late_by: Delay,
  events _events: fn(data, Row(key, row), Step) -> List(event),
) -> Input(data, event) {
  panic as "tazuna's functions run only in the engine"
}

// Outputs

/// What a service tells others.
pub type Output(data, event)

/// The messages that each event sends on a topic, and what is promised of each such message to all who hear it.
pub fn send(
  to _to: Topic(message),
  messages _messages: fn(event) -> Bag(message),
  promises _promises: List(Rule(fn(message, Instant, Past) -> Bool)),
) -> Output(data, event) {
  panic as "tazuna's functions run only in the engine"
}

// Parties and the whole

/// Data that only its own events change.
pub type Service

/// A company or a system outside, known by what it promises.
pub type External

/// All services and externals that talk to each other.
pub type Spec

/// A topic that an external hears.
pub type Taken

/// A topic that an external sends on.
pub type Promised

/// `start` is the data at first, and `apply` says how an event changes it. `always` must be true after each step.
///
/// Others may rest on the promises and on `deadlines`, never on `always` or `own_deadlines`.
pub fn service(
  _name: String,
  start _start: data,
  apply _apply: fn(data, event) -> data,
  inputs _inputs: List(Input(data, event)),
  outputs _outputs: List(Output(data, event)),
  always _always: List(Rule(fn(data, OwnPast(event)) -> Bool)),
  deadlines _deadlines: List(Deadline(Past)),
  own_deadlines _own_deadlines: List(Deadline(OwnPast(event))),
) -> Service {
  panic as "tazuna's functions run only in the engine"
}

/// What the spec counts on from someone outside. It is assumed, never proved.
pub fn external(
  _name: String,
  inputs _inputs: List(Taken),
  outputs _outputs: List(Promised),
  deadlines _deadlines: List(Deadline(Past)),
) -> External {
  panic as "tazuna's functions run only in the engine"
}

/// The external hears this topic.
pub fn receives(from _from: Topic(message)) -> Taken {
  panic as "tazuna's functions run only in the engine"
}

/// What an external sends on a topic. It has no `messages`: nobody knows when it sends.
pub fn sends(
  to _to: Topic(message),
  promises _promises: List(Rule(fn(message, Instant, Past) -> Bool)),
) -> Promised {
  panic as "tazuna's functions run only in the engine"
}

/// The whole. The root module's `spec` function returns it.
pub fn spec(
  services _services: List(Service),
  externals _externals: List(External),
) -> Spec {
  panic as "tazuna's functions run only in the engine"
}

// How far to look

/// How far `explore` looks. It changes nothing of what the spec means.
pub type Model

/// How much one collection of the data may hold, where it is not `at_most` of the model.
pub type CollectionLimit

/// Values that `explore` tries besides those it finds in the spec.
pub type Values {
  Ints(List(Int))
  Strings(List(String))
  Dates(List(Date))
  /// How many more ids from outside each `Id` of an input takes.
  OutsideIds(Int)
}

/// `at_most` is how much each collection of the data may hold, but for those in `except`.
pub fn model(
  at_most _at_most: Int,
  except _except: List(CollectionLimit),
  values _values: List(Values),
) -> Model {
  panic as "tazuna's functions run only in the engine"
}

/// One table, bag or list of the data that may hold more or less.
pub fn limit(
  of _of: fn(data) -> collection,
  at_most _at_most: Int,
) -> CollectionLimit {
  panic as "tazuna's functions run only in the engine"
}

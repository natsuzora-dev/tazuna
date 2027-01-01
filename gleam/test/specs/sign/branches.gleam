//// Each branch tells whether it is open.

import specs/sign/topics.{type Sign, type SignTurned, SignTurned}
import tazuna.{
  type Ask, type Id, type Input, type Output, type OwnPast, type Past, type Rule,
  type Service,
}
import tazuna/bag
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

pub type Data {
  Data(turns: Table(Id, Int))
}

pub type Event {
  Turned(branch: Id, to: Sign, number: Int)
}

pub type Staff {
  Staff
}

pub fn service() -> Service {
  tazuna.service(
    "branches",
    start: Data(turns: table.new()),
    apply: apply,
    inputs: [turn_sign()],
    outputs: [send_signs()],
    always: [no_number_told_is_above_the_count()],
    deadlines: [],
    own_deadlines: [],
  )
}

fn apply(data: Data, event: Event) -> Data {
  let Turned(branch:, number:, ..) = event
  Data(turns: table.insert(data.turns, branch, number))
}

// Inputs

pub type Turn {
  Turn(branch: Id, to: Sign)
}

fn turn_sign() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [],
    events: fn(data: Data, ask: Ask(Staff, Turn), _step) {
      let number = case table.get(data.turns, ask.what.branch) {
        Ok(last) -> last + 1
        Error(Nil) -> 1
      }
      Ok([Turned(ask.what.branch, ask.what.to, number)])
    },
    ensures: [],
  )
}

// Outputs

fn send_signs() -> Output(Data, Event) {
  tazuna.send(
    to: topics.signs(),
    messages: fn(event) {
      let Turned(branch:, to:, number:) = event
      bag.from_list([SignTurned(branch:, to:, number:)])
    },
    promises: [numbers_go_up()],
  )
}

fn numbers_go_up() -> Rule(fn(SignTurned, Instant, Past) -> Bool) {
  tazuna.rule(fn(turn: SignTurned, _sent_at, past) {
    bag.all(tazuna.history(past, topics.signs()), satisfying: fn(earlier) {
      earlier.message.branch != turn.branch
      || earlier.message.number < turn.number
    })
  })
}

// Always

/// The next number is one above the count, so it is above all that was told.
fn no_number_told_is_above_the_count() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    bag.all(tazuna.history(own.shared, topics.signs()), satisfying: fn(told) {
      case table.get(data.turns, told.message.branch) {
        Ok(last) -> told.message.number <= last
        Error(Nil) -> False
      }
    })
  })
}

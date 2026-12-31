//// Takes bookings for branches that are open, as far as it knows.

import specs/sign/topics.{type SignTurned, Open, SignTurned}
import tazuna.{type Ask, type Id, type Input, type Service, type Step, AtMost}
import tazuna/duration
import tazuna/table.{type Table}

pub type Data {
  Data(signs: Table(Id, SignTurned), seats: Table(Id, Id))
}

pub type Event {
  SignHeard(turn: SignTurned)
  Booked(booking: Id, branch: Id)
}

pub type Guest {
  Guest
}

pub type Refusal {
  NotOpen
}

pub fn service() -> Service {
  tazuna.service(
    "bookings",
    start: Data(signs: table.new(), seats: table.new()),
    apply: apply,
    inputs: [hear_signs(), book()],
    outputs: [],
    always: [],
    deadlines: [],
    own_deadlines: [],
  )
}

fn apply(data: Data, event: Event) -> Data {
  case event {
    SignHeard(turn:) ->
      Data(..data, signs: table.insert(data.signs, turn.branch, turn))
    Booked(booking:, branch:) ->
      Data(..data, seats: table.insert(data.seats, booking, branch))
  }
}

// Inputs

fn hear_signs() -> Input(Data, Event) {
  tazuna.on_message(
    from: topics.signs(),
    late_by: AtMost(duration.minutes(5)),
    events: fn(data: Data, turn: SignTurned, _step) {
      case table.get(data.signs, turn.branch) {
        Ok(known) if known.number >= turn.number -> []
        _ -> [SignHeard(turn:)]
      }
    },
  )
}

fn book() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Guest },
    requires: [],
    events: fn(data: Data, ask: Ask(Guest, Id), step: Step) {
      case table.get(data.signs, ask.what) {
        Ok(SignTurned(to: Open, ..)) ->
          Ok([Booked(tazuna.new_id(step, "booking"), ask.what)])
        Ok(_) | Error(Nil) -> Error(NotOpen)
      }
    },
    ensures: [],
  )
}

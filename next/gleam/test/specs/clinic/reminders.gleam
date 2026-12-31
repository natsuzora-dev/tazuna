//// Hears the news, and texts a patient who missed an appointment, unless the
//// doctor is closed as far as it knows.

import gleam/option.{None, Some}
import specs/clinic/topics.{type SignTurned, type Text, Closed, Text}
import tazuna.{
  type Deadline, type Id, type Input, type Output, type OwnPast, type Past,
  type Rule, type Service, AtMost, NoLimit,
}
import tazuna/bag
import tazuna/duration
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

pub type Data {
  /// The newest sign heard of each doctor, and the missed appointments seen.
  Data(signs: Table(Id, SignTurned), seen: Table(Id, Nil))
}

pub type Event {
  SignHeard(turn: SignTurned)
  TextNeeded(appointment: Id, patient: Id, doctor: Id)
  /// The doctor is closed, as far as we know.
  TextSkipped(appointment: Id)
}

pub fn service() -> Service {
  tazuna.service(
    "reminders",
    start: Data(signs: table.new(), seen: table.new()),
    apply: apply,
    inputs: [hear_news(), hear_signs()],
    outputs: [send_texts()],
    always: [
      an_appointment_with_a_text_was_seen(),
      a_missed_one_heard_is_settled(),
      an_appointment_seen_is_settled(),
    ],
    deadlines: [],
    own_deadlines: [a_missed_patient_is_texted_or_skipped_in_time()],
  )
}

fn apply(data: Data, event: Event) -> Data {
  case event {
    SignHeard(turn:) ->
      Data(..data, signs: table.insert(data.signs, turn.doctor, turn))
    TextNeeded(appointment:, ..) | TextSkipped(appointment:) ->
      Data(..data, seen: table.insert(data.seen, appointment, Nil))
  }
}

// Inputs

fn hear_news() -> Input(Data, Event) {
  tazuna.on_message(
    from: topics.news(),
    late_by: AtMost(duration.minutes(5)),
    events: fn(data: Data, message, _step) {
      case message {
        topics.Missed(appointment:, patient:, doctor:) ->
          case table.get(data.seen, appointment), is_closed(data, doctor) {
            Ok(Nil), _ -> []
            Error(Nil), True -> [TextSkipped(appointment:)]
            Error(Nil), False -> [TextNeeded(appointment:, patient:, doctor:)]
          }
        topics.Booked(..) | topics.Cancelled(..) | topics.Attended(..) -> []
      }
    },
  )
}

fn is_closed(data: Data, doctor: Id) -> Bool {
  case table.get(data.signs, doctor) {
    Ok(turn) -> turn.to == Closed
    Error(Nil) -> False
  }
}

fn hear_signs() -> Input(Data, Event) {
  tazuna.on_message(
    from: topics.signs(),
    late_by: NoLimit,
    events: fn(data: Data, turn: SignTurned, _step) {
      case table.get(data.signs, turn.doctor) {
        Ok(known) if known.number >= turn.number -> []
        _ -> [SignHeard(turn:)]
      }
    },
  )
}

// Outputs

fn send_texts() -> Output(Data, Event) {
  tazuna.send(
    to: topics.texts(),
    messages: fn(event) {
      bag.from_list(case event {
        TextNeeded(appointment:, patient:, doctor:) -> [
          Text(appointment:, patient:, doctor:),
        ]
        SignHeard(..) | TextSkipped(..) -> []
      })
    },
    promises: [only_for_a_missed_appointment(), one_text_for_an_appointment()],
  )
}

fn only_for_a_missed_appointment() -> Rule(fn(Text, Instant, Past) -> Bool) {
  tazuna.rule(fn(text: Text, _sent_at, past) {
    bag.any(tazuna.history(past, topics.news()), satisfying: fn(sent) {
      sent.message == topics.Missed(text.appointment, text.patient, text.doctor)
    })
  })
}

fn one_text_for_an_appointment() -> Rule(fn(Text, Instant, Past) -> Bool) {
  tazuna.rule(fn(text: Text, _sent_at, past) {
    !bag.any(tazuna.history(past, topics.texts()), satisfying: fn(earlier) {
      earlier.message.appointment == text.appointment
    })
  })
}

// Always

fn an_appointment_with_a_text_was_seen() -> Rule(
  fn(Data, OwnPast(Event)) -> Bool,
) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    bag.all(tazuna.history(own.shared, topics.texts()), satisfying: fn(text) {
      table.get(data.seen, text.message.appointment) == Ok(Nil)
    })
  })
}

fn a_missed_one_heard_is_settled() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(_data: Data, own: OwnPast(Event)) {
    bag.all(tazuna.heard(own, topics.news()), satisfying: fn(heard) {
      case heard.message {
        topics.Missed(appointment:, ..) -> is_settled(own, appointment)
        topics.Booked(..) | topics.Cancelled(..) | topics.Attended(..) -> True
      }
    })
  })
}

fn an_appointment_seen_is_settled() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    table.all(data.seen, satisfying: fn(appointment, _) {
      is_settled(own, appointment)
    })
  })
}

/// We have written, or decided that we need not.
fn is_settled(own: OwnPast(Event), appointment: Id) -> Bool {
  bag.any(own.events, satisfying: fn(event) {
    case event.message {
      TextNeeded(appointment: settled, ..)
      | TextSkipped(appointment: settled) -> settled == appointment
      SignHeard(..) -> False
    }
  })
}

// Deadlines

fn a_missed_patient_is_texted_or_skipped_in_time() -> Deadline(OwnPast(Event)) {
  tazuna.deadline(
    after: topics.news(),
    by: fn(message, sent_at) {
      case message {
        topics.Missed(..) -> Some(instant.add(sent_at, duration.minutes(10)))
        topics.Booked(..) | topics.Cancelled(..) | topics.Attended(..) -> None
      }
    },
    done: fn(missed, own) { is_settled(own, missed.appointment) },
  )
}

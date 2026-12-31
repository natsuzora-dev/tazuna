//// Patients book a time with a doctor. The insurer is asked whether it pays.

import gleam/option.{type Option, None, Some}
import gleam/result
import specs/clinic/topics.{type News, type Reply, type Sign}
import tazuna.{
  type Ask, type Change, type Deadline, type Id, type Input, type Output,
  type OwnPast, type Past, type Row, type Rule, type Service, type Step, AtMost,
  NoLimit, Row,
}
import tazuna/bag
import tazuna/duration
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

pub type Data {
  /// How often each doctor's sign was turned is kept in `turns`.
  Data(appointments: Table(Id, Appointment), turns: Table(Id, Int))
}

pub type Appointment {
  Appointment(
    patient: Id,
    doctor: Id,
    at: Instant,
    booked_at: Instant,
    paid: Bool,
    standing: Standing,
    remark: String,
  )
}

pub type Standing {
  Awaited
  WasCancelled
  WasMissed
  WasAttended
}

pub type Event {
  WasBooked(
    appointment: Id,
    patient: Id,
    doctor: Id,
    at: Instant,
    booked_at: Instant,
  )
  Cancelled(appointment: Id)
  InsurerAgreed(appointment: Id)
  MarkedAttended(appointment: Id)
  BecameMissed(appointment: Id, patient: Id, doctor: Id)
  RemarkWritten(appointment: Id, remark: String)
  SignSet(doctor: Id, sign: Sign, number: Int)
}

pub type Caller {
  Patient(id: Id)
  Desk
  Anyone
}

pub type Refusal {
  DoctorTaken
  TimeHasPassed
  NoSuchAppointment
  NoLongerAwaited
  NotYours
}

pub fn service() -> Service {
  tazuna.service(
    "appointments",
    start: Data(appointments: table.new(), turns: table.new()),
    apply: apply,
    inputs: [
      book(),
      cancel(),
      attend(),
      write_remark(),
      set_sign(),
      hear_insurer(),
      insurer_was_silent(),
      time_went_by(),
      how_many(),
    ],
    outputs: [send_news(), ask_insurer(), send_signs()],
    always: [
      one_patient_at_a_time(),
      each_appointment_stands_as_was_told(),
      each_booking_told_is_known(),
      no_number_told_is_above_the_count(),
    ],
    deadlines: [settled_within_a_day_after_its_time()],
    own_deadlines: [],
  )
}

fn apply(data: Data, event: Event) -> Data {
  case event {
    WasBooked(appointment:, patient:, doctor:, at:, booked_at:) -> {
      let new =
        Appointment(
          patient:,
          doctor:,
          at:,
          booked_at:,
          paid: False,
          standing: Awaited,
          remark: "",
        )
      Data(
        ..data,
        appointments: table.insert(data.appointments, appointment, new),
      )
    }
    Cancelled(appointment:) ->
      change(data, appointment, fn(a) {
        Appointment(..a, standing: WasCancelled)
      })
    InsurerAgreed(appointment:) ->
      change(data, appointment, fn(a) { Appointment(..a, paid: True) })
    MarkedAttended(appointment:) ->
      change(data, appointment, fn(a) {
        Appointment(..a, standing: WasAttended)
      })
    BecameMissed(appointment:, ..) ->
      change(data, appointment, fn(a) { Appointment(..a, standing: WasMissed) })
    RemarkWritten(appointment:, remark:) ->
      change(data, appointment, fn(a) { Appointment(..a, remark:) })
    SignSet(doctor:, number:, ..) ->
      Data(..data, turns: table.insert(data.turns, doctor, number))
  }
}

fn change(data: Data, id: Id, with: fn(Appointment) -> Appointment) -> Data {
  case table.get(data.appointments, id) {
    Ok(a) ->
      Data(..data, appointments: table.insert(data.appointments, id, with(a)))
    Error(Nil) -> data
  }
}

fn awaited(data: Data, id: Id) -> Result(Appointment, Refusal) {
  use a <- table.lookup(data.appointments, id, or: NoSuchAppointment)
  use <- refuse(unless: a.standing == Awaited, with: NoLongerAwaited)
  Ok(a)
}

/// Goes on only when `unless` holds.
fn refuse(
  unless holds: Bool,
  with refusal: Refusal,
  or next: fn() -> Result(a, Refusal),
) -> Result(a, Refusal) {
  case holds {
    True -> next()
    False -> Error(refusal)
  }
}

// Inputs

pub type Booking {
  Booking(patient: Id, doctor: Id, at: Instant)
}

fn book() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask: Ask(Caller, Booking)) {
      ask.who == Patient(ask.what.patient)
    },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Booking), step: Step) {
      use <- refuse(
        unless: instant.is_after(ask.what.at, step.now),
        with: TimeHasPassed,
      )
      use <- refuse(
        unless: !table.any(data.appointments, satisfying: fn(_id, a) {
          a.standing != WasCancelled
          && a.doctor == ask.what.doctor
          && a.at == ask.what.at
        }),
        with: DoctorTaken,
      )
      Ok([
        WasBooked(
          appointment: tazuna.new_id(step, "appointment"),
          patient: ask.what.patient,
          doctor: ask.what.doctor,
          at: ask.what.at,
          booked_at: step.now,
        ),
      ])
    },
    ensures: [one_more_appointment()],
  )
}

fn one_more_appointment() -> Rule(
  fn(Change(Data), Ask(Caller, Booking), Step) -> Bool,
) {
  tazuna.rule(fn(data: Change(Data), _ask: Ask(Caller, Booking), _step) {
    table.size(data.after.appointments)
    == table.size(data.before.appointments) + 1
  })
}

fn cancel() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who != Anyone },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), _step) {
      use appointment <- result.try(awaited(data, ask.what))
      let may_cancel =
        ask.who == Desk || ask.who == Patient(appointment.patient)
      use <- refuse(unless: may_cancel, with: NotYours)
      Ok([Cancelled(appointment: ask.what)])
    },
    ensures: [],
  )
}

fn attend() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Desk },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), _step) {
      case awaited(data, ask.what) {
        Ok(_) -> Ok([MarkedAttended(appointment: ask.what)])
        Error(refusal) -> Error(refusal)
      }
    },
    ensures: [],
  )
}

pub type Remark {
  Remark(appointment: Id, text: String)
}

fn write_remark() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Desk },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Remark), _step) {
      use _a <- table.lookup(
        data.appointments,
        ask.what.appointment,
        or: NoSuchAppointment,
      )
      Ok([RemarkWritten(ask.what.appointment, ask.what.text)])
    },
    ensures: [],
  )
}

pub type SignWish {
  SignWish(doctor: Id, sign: Sign)
}

fn set_sign() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Desk },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, SignWish), _step) -> Result(
      List(Event),
      Refusal,
    ) {
      let number = case table.get(data.turns, ask.what.doctor) {
        Ok(last) -> last + 1
        Error(Nil) -> 1
      }
      Ok([SignSet(ask.what.doctor, ask.what.sign, number)])
    },
    ensures: [],
  )
}

fn hear_insurer() -> Input(Data, Event) {
  tazuna.on_message(
    from: topics.replies(),
    late_by: NoLimit,
    events: fn(data, reply: Reply, _step) {
      let id = reply.asked.appointment
      case awaited(data, id), reply {
        Ok(_), topics.Pays(..) -> [InsurerAgreed(id)]
        Ok(_), topics.DoesNotPay(..) -> [Cancelled(id)]
        Error(_), _ -> []
      }
    },
  )
}

fn insurer_was_silent() -> Input(Data, Event) {
  tazuna.on_timer(
    rows: fn(data: Data) { data.appointments },
    due: fn(a: Appointment) -> Option(Instant) {
      case a.standing == Awaited && !a.paid {
        True -> Some(instant.add(a.booked_at, duration.hours(2)))
        False -> None
      }
    },
    late_by: AtMost(duration.minutes(10)),
    events: fn(_data, row: Row(Id, Appointment), _step) { [Cancelled(row.key)] },
  )
}

fn time_went_by() -> Input(Data, Event) {
  tazuna.on_timer(
    rows: fn(data: Data) { data.appointments },
    due: fn(a: Appointment) -> Option(Instant) {
      case a.standing {
        Awaited -> Some(instant.add(a.at, duration.hours(1)))
        WasCancelled | WasMissed | WasAttended -> None
      }
    },
    late_by: AtMost(duration.hours(1)),
    events: fn(_data, row: Row(Id, Appointment), _step) {
      let Row(key: appointment, value: a) = row
      [BecameMissed(appointment:, patient: a.patient, doctor: a.doctor)]
    },
  )
}

fn how_many() -> Input(Data, Event) {
  tazuna.on_query(
    allows: fn(_ask) { True },
    requires: [],
    result: fn(data: Data, ask: Ask(Caller, Id), _now) {
      table.count(data.appointments, where: fn(_id, a) {
        a.doctor == ask.what && a.standing == Awaited
      })
    },
  )
}

// Outputs

fn send_news() -> Output(Data, Event) {
  tazuna.send(
    to: topics.news(),
    messages: fn(event) {
      bag.from_list(case event {
        WasBooked(appointment:, patient:, doctor:, at:, ..) -> [
          topics.Booked(appointment:, patient:, doctor:, at:),
        ]
        Cancelled(appointment:) -> [topics.Cancelled(appointment:)]
        BecameMissed(appointment:, patient:, doctor:) -> [
          topics.Missed(appointment:, patient:, doctor:),
        ]
        MarkedAttended(appointment:) -> [topics.Attended(appointment:)]
        InsurerAgreed(..) | RemarkWritten(..) | SignSet(..) -> []
      })
    },
    promises: [
      ended_only_after_booked(),
      ends_at_most_once(),
    ],
  )
}

fn ended_only_after_booked() -> Rule(fn(News, Instant, Past) -> Bool) {
  tazuna.rule(fn(message, _sent_at, past) {
    is_booking(message) || was_booked(past, message.appointment)
  })
}

fn ends_at_most_once() -> Rule(fn(News, Instant, Past) -> Bool) {
  tazuna.rule(fn(message, _sent_at, past) {
    case is_booking(message) {
      True -> !was_booked(past, message.appointment)
      False -> !has_ended(past, message.appointment)
    }
  })
}

fn is_booking(message: News) -> Bool {
  case message {
    topics.Booked(..) -> True
    topics.Cancelled(..) | topics.Missed(..) | topics.Attended(..) -> False
  }
}

fn was_booked(past: Past, id: Id) -> Bool {
  bag.any(tazuna.history(past, topics.news()), satisfying: fn(sent) {
    is_booking(sent.message) && sent.message.appointment == id
  })
}

fn has_ended(past: Past, id: Id) -> Bool {
  bag.any(tazuna.history(past, topics.news()), satisfying: fn(sent) {
    !is_booking(sent.message) && sent.message.appointment == id
  })
}

fn ask_insurer() -> Output(Data, Event) {
  tazuna.send(
    to: topics.questions(),
    messages: fn(event) {
      bag.from_list(case event {
        WasBooked(appointment:, patient:, ..) -> [
          topics.Question(appointment:, patient:),
        ]
        Cancelled(..)
        | InsurerAgreed(..)
        | MarkedAttended(..)
        | BecameMissed(..)
        | RemarkWritten(..)
        | SignSet(..) -> []
      })
    },
    promises: [],
  )
}

fn send_signs() -> Output(Data, Event) {
  tazuna.send(
    to: topics.signs(),
    messages: fn(event) {
      bag.from_list(case event {
        SignSet(doctor:, sign:, number:) -> [
          topics.SignTurned(doctor:, to: sign, number:),
        ]
        WasBooked(..)
        | Cancelled(..)
        | InsurerAgreed(..)
        | MarkedAttended(..)
        | BecameMissed(..)
        | RemarkWritten(..) -> []
      })
    },
    promises: [numbers_go_up()],
  )
}

fn numbers_go_up() -> Rule(fn(topics.SignTurned, Instant, Past) -> Bool) {
  tazuna.rule(fn(turn: topics.SignTurned, _sent_at, past) {
    bag.all(tazuna.history(past, topics.signs()), satisfying: fn(earlier) {
      earlier.message.doctor != turn.doctor
      || earlier.message.number < turn.number
    })
  })
}

// Always

fn one_patient_at_a_time() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own: OwnPast(Event)) {
    table.all(data.appointments, satisfying: fn(_id, one) {
      one.standing == WasCancelled
      || table.count(data.appointments, where: fn(_other_id, other) {
        other.standing != WasCancelled
        && other.doctor == one.doctor
        && other.at == one.at
      })
      == 1
    })
  })
}

/// An appointment is awaited until its end was told.
fn each_appointment_stands_as_was_told() -> Rule(
  fn(Data, OwnPast(Event)) -> Bool,
) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    table.all(data.appointments, satisfying: fn(id, a) {
      let is_awaited = a.standing == Awaited
      was_booked(own.shared, id) && is_awaited == !has_ended(own.shared, id)
    })
  })
}

fn each_booking_told_is_known() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    bag.all(tazuna.history(own.shared, topics.news()), satisfying: fn(told) {
      case told.message {
        topics.Booked(appointment:, at:, ..) ->
          case table.get(data.appointments, appointment) {
            Ok(a) -> a.at == at
            Error(Nil) -> False
          }
        topics.Cancelled(..) | topics.Missed(..) | topics.Attended(..) -> True
      }
    })
  })
}

/// The next number is one above the count, so it is above all that was told.
fn no_number_told_is_above_the_count() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    bag.all(tazuna.history(own.shared, topics.signs()), satisfying: fn(told) {
      case table.get(data.turns, told.message.doctor) {
        Ok(last) -> told.message.number <= last
        Error(Nil) -> False
      }
    })
  })
}

// Deadlines

fn settled_within_a_day_after_its_time() -> Deadline(Past) {
  tazuna.deadline(
    after: topics.news(),
    by: fn(message, _sent_at) {
      case message {
        topics.Booked(at:, ..) -> Some(instant.add(at, duration.days(1)))
        topics.Cancelled(..) | topics.Missed(..) | topics.Attended(..) -> None
      }
    },
    done: fn(booked: News, past) { has_ended(past, booked.appointment) },
  )
}

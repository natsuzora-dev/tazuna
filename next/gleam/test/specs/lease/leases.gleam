//// A harder one, to test the grammar: a device renews its lease each minute.
//// A lease ends when no renewal was heard for five minutes.

import gleam/option.{Some}
import specs/lease/topics.{type Ending, type Renewal, LeaseEnded, Renewal}
import tazuna.{
  type Deadline, type Id, type Input, type Output, type OwnPast, type Past,
  type Row, type Rule, type Service, type Step, AtMost,
}
import tazuna/bag
import tazuna/duration
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

pub type Data {
  /// When each lease ends, and the newest renewal heard.
  Data(ends: Table(Id, Instant), newest: Table(Id, Int))
}

pub type Event {
  Extended(lease: Id, number: Int, ends: Instant)
  Ended(lease: Id)
}

pub fn service() -> Service {
  tazuna.service(
    "leases",
    start: Data(ends: table.new(), newest: table.new()),
    apply: apply,
    inputs: [hear_renewals(), lease_ran_out()],
    outputs: [send_endings()],
    always: [
      what_was_heard_is_known(),
      what_is_known_was_heard(),
      a_renewal_heard_is_over_or_ends_in_time(),
    ],
    deadlines: [a_silent_lease_ends_in_seven_minutes()],
    own_deadlines: [],
  )
}

fn apply(data: Data, event: Event) -> Data {
  case event {
    Extended(lease:, number:, ends:) ->
      Data(
        ends: table.insert(data.ends, lease, ends),
        newest: table.insert(data.newest, lease, number),
      )
    Ended(lease:) -> Data(..data, ends: table.delete(data.ends, lease))
  }
}

// Inputs

fn hear_renewals() -> Input(Data, Event) {
  tazuna.on_message(
    from: topics.renewals(),
    late_by: AtMost(duration.minutes(1)),
    events: fn(data: Data, renewal: Renewal, step: Step) {
      case table.get(data.newest, renewal.lease) {
        Ok(known) if known >= renewal.number -> []
        _ -> [
          Extended(
            lease: renewal.lease,
            number: renewal.number,
            ends: instant.add(step.now, duration.minutes(5)),
          ),
        ]
      }
    },
  )
}

fn lease_ran_out() -> Input(Data, Event) {
  tazuna.on_timer(
    rows: fn(data: Data) { data.ends },
    due: fn(ends) { Some(ends) },
    late_by: AtMost(duration.minutes(1)),
    events: fn(_data, over: Row(Id, Instant), _step) { [Ended(over.key)] },
  )
}

// Outputs

fn send_endings() -> Output(Data, Event) {
  tazuna.send(
    to: topics.endings(),
    messages: fn(event) {
      bag.from_list(case event {
        Ended(lease:) -> [LeaseEnded(lease:)]
        Extended(..) -> []
      })
    },
    promises: [no_renewed_lease_ends()],
  )
}

/// A renewal of the last minute may still be under way. One of five minutes
/// ago keeps nothing: a row may end in just that millisecond.
fn no_renewed_lease_ends() -> Rule(fn(Ending, Instant, Past) -> Bool) {
  tazuna.rule(fn(ending: Ending, now, past) {
    !bag.any(tazuna.history(past, topics.renewals()), satisfying: fn(sent) {
      let is_old =
        !instant.is_before(now, instant.add(sent.at, duration.minutes(5)))
      let is_on_its_way =
        !instant.is_after(now, instant.add(sent.at, duration.minutes(1)))
      sent.message.lease == ending.lease && !is_old && !is_on_its_way
    })
  })
}

// Always

fn what_was_heard_is_known() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    bag.all(tazuna.heard(own, topics.renewals()), satisfying: fn(heard) {
      case table.get(data.newest, heard.message.lease) {
        Ok(number) -> number >= heard.message.number
        Error(Nil) -> False
      }
    })
  })
}

fn what_is_known_was_heard() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    table.all(data.newest, satisfying: fn(lease, number) {
      bag.any(tazuna.heard(own, topics.renewals()), satisfying: fn(heard) {
        heard.message == Renewal(lease:, number:)
      })
    })
  })
}

/// A row ends five minutes after its renewal was heard: at least five and at
/// most six after it was sent.
fn a_renewal_heard_is_over_or_ends_in_time() -> Rule(
  fn(Data, OwnPast(Event)) -> Bool,
) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    bag.all(tazuna.heard(own, topics.renewals()), satisfying: fn(heard) {
      let first = instant.add(heard.at, duration.minutes(5))
      let last = instant.add(heard.at, duration.minutes(6))
      case table.get(data.ends, heard.message.lease) {
        Ok(ends) ->
          !instant.is_before(ends, first)
          && {
            !instant.is_after(ends, last) || is_over(heard.message, own.shared)
          }
        Error(Nil) -> is_over(heard.message, own.shared)
      }
    })
  })
}

// Deadlines

fn a_silent_lease_ends_in_seven_minutes() -> Deadline(Past) {
  tazuna.deadline(
    after: topics.renewals(),
    by: fn(_renewal, sent_at) {
      Some(instant.add(sent_at, duration.minutes(7)))
    },
    done: is_over,
  )
}

/// The lease has ended, or a newer renewal was sent.
fn is_over(renewal: Renewal, past: Past) -> Bool {
  bag.any(tazuna.history(past, topics.endings()), satisfying: fn(sent) {
    sent.message == LeaseEnded(renewal.lease)
  })
  || bag.any(tazuna.history(past, topics.renewals()), satisfying: fn(sent) {
    sent.message.lease == renewal.lease && sent.message.number > renewal.number
  })
}

//// Hears what lending tells, and writes to a member whose book is overdue.

import gleam/option.{None, Some}
import specs/library/topics.{type Letter, type News, Letter}
import tazuna.{
  type Deadline, type Id, type Input, type Output, type OwnPast, type Past,
  type Rule, type Service, type Topic, AtMost,
}
import tazuna/bag
import tazuna/duration
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

pub type Data {
  /// The loans that a letter was written for. The news may arrive twice.
  Data(written: Table(Id, Nil))
}

pub type Event {
  LetterNeeded(loan: Id, book: Id, member: Id)
}

pub fn service() -> Service {
  tazuna.service(
    "mail",
    start: Data(written: table.new()),
    apply: apply,
    inputs: [hear_news()],
    outputs: [send_letters()],
    always: [
      overdue_heard_means_a_letter(),
      a_loan_is_remembered_when_its_letter_left(),
    ],
    deadlines: [a_letter_within_five_minutes_of_overdue()],
    own_deadlines: [],
  )
}

fn apply(data: Data, event: Event) -> Data {
  let LetterNeeded(loan:, ..) = event
  Data(written: table.insert(data.written, loan, Nil))
}

// Inputs

fn hear_news() -> Input(Data, Event) {
  tazuna.on_message(
    from: topics.news(),
    late_by: AtMost(duration.minutes(5)),
    events: fn(data: Data, message, _step) {
      case message {
        topics.BookOverdue(loan:, book:, member:) ->
          case table.get(data.written, loan) {
            Ok(Nil) -> []
            Error(Nil) -> [LetterNeeded(loan:, book:, member:)]
          }
        topics.BookLent(..) | topics.BookReturned(..) -> []
      }
    },
  )
}

// Outputs

fn send_letters() -> Output(Data, Event) {
  tazuna.send(
    to: topics.letters(),
    messages: fn(event) {
      let LetterNeeded(loan:, book:, member:) = event
      bag.from_list([Letter(loan:, book:, member:)])
    },
    promises: [only_for_an_overdue_book(), one_letter_for_a_loan()],
  )
}

fn only_for_an_overdue_book() -> Rule(fn(Letter, Instant, Past) -> Bool) {
  tazuna.rule(fn(letter, _sent_at, past) {
    was_said(past, topics.news(), cause_of(letter))
  })
}

fn cause_of(letter: Letter) -> News {
  topics.BookOverdue(
    loan: letter.loan,
    book: letter.book,
    member: letter.member,
  )
}

fn one_letter_for_a_loan() -> Rule(fn(Letter, Instant, Past) -> Bool) {
  tazuna.rule(fn(letter, _sent_at, past) {
    !was_said(past, topics.letters(), letter)
  })
}

// Always

fn overdue_heard_means_a_letter() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(_data, own: OwnPast(Event)) {
    bag.all(tazuna.heard(own, topics.news()), satisfying: fn(heard) {
      case heard.message {
        topics.BookOverdue(loan:, ..) -> has_letter(own.shared, loan)
        topics.BookLent(..) | topics.BookReturned(..) -> True
      }
    })
  })
}

fn a_loan_is_remembered_when_its_letter_left() -> Rule(
  fn(Data, OwnPast(Event)) -> Bool,
) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    table.all(data.written, satisfying: fn(loan, _) {
      has_letter(own.shared, loan)
    })
    && bag.all(
      tazuna.history(own.shared, topics.letters()),
      satisfying: fn(letter) {
        table.get(data.written, letter.message.loan) == Ok(Nil)
      },
    )
  })
}

// Deadlines

fn a_letter_within_five_minutes_of_overdue() -> Deadline(Past) {
  tazuna.deadline(
    after: topics.news(),
    by: fn(message, sent_at) {
      case message {
        topics.BookOverdue(..) ->
          Some(instant.add(sent_at, duration.minutes(5)))
        topics.BookLent(..) | topics.BookReturned(..) -> None
      }
    },
    done: fn(message, past) { has_letter(past, message.loan) },
  )
}

fn has_letter(past: Past, loan: Id) -> Bool {
  bag.any(tazuna.history(past, topics.letters()), satisfying: fn(letter) {
    letter.message.loan == loan
  })
}

fn was_said(past: Past, topic: Topic(message), message: message) -> Bool {
  bag.any(tazuna.history(past, topic), satisfying: fn(said) {
    said.message == message
  })
}

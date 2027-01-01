//// Members borrow books for 14 days. A book that is still out then is
//// overdue. Staff keep notes about a loan, which nobody else hears.

import gleam/option.{type Option, None, Some}
import specs/library/topics.{type News}
import tazuna.{
  type Ask, type Change, type Deadline, type Id, type Input, type Output,
  type OwnPast, type Past, type Row, type Rule, type Service, type Step,
  type Topic, AtMost, Row,
}
import tazuna/bag
import tazuna/duration.{type Duration}
import tazuna/instant.{type Instant}
import tazuna/table.{type Table}

pub type Data {
  /// The books that are out, by book.
  Data(loans: Table(Id, Loan))
}

pub type Loan {
  Loan(id: Id, member: Id, note: String, due: Due)
}

pub type Due {
  DueAt(Instant)
  FoundOverdue
}

pub type Event {
  Lent(loan: Id, book: Id, member: Id, due: Instant)
  Returned(loan: Id, book: Id)
  NoteWritten(book: Id, note: String)
  BecameOverdue(loan: Id, book: Id, member: Id)
}

pub type Caller {
  Member
  Staff
}

pub type Refusal {
  AlreadyOut
  NotOut
}

pub fn service() -> Service {
  tazuna.service(
    "lending",
    start: Data(loans: table.new()),
    apply: apply,
    inputs: [borrow(), give_back(), write_note(), book_is_due()],
    outputs: [send_news()],
    always: [
      a_book_that_is_out_was_told_as_lent(),
      found_overdue_means_told(),
      a_loan_told_and_not_over_is_out(),
      a_loan_is_of_one_book(),
    ],
    deadlines: [overdue_within_a_day_unless_returned()],
    own_deadlines: [],
  )
}

fn apply(data: Data, event: Event) -> Data {
  case event {
    Lent(loan:, book:, member:, due:) ->
      Data(loans: table.insert(
        data.loans,
        book,
        Loan(id: loan, member:, note: "", due: DueAt(due)),
      ))
    Returned(book:, ..) -> Data(loans: table.delete(data.loans, book))
    NoteWritten(book:, note:) ->
      change_loan(data, book, fn(loan) { Loan(..loan, note:) })
    BecameOverdue(book:, ..) ->
      change_loan(data, book, fn(loan) { Loan(..loan, due: FoundOverdue) })
  }
}

fn change_loan(data: Data, book: Id, with: fn(Loan) -> Loan) -> Data {
  case table.get(data.loans, book) {
    Ok(loan) -> Data(loans: table.insert(data.loans, book, with(loan)))
    Error(Nil) -> data
  }
}

fn time_to_read() -> Duration {
  duration.days(14)
}

// Inputs

pub type Borrow {
  Borrow(book: Id, member: Id)
}

fn borrow() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Member },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Borrow), step: Step) {
      case table.get(data.loans, ask.what.book) {
        Ok(_) -> Error(AlreadyOut)
        Error(Nil) ->
          Ok([
            Lent(
              loan: tazuna.new_id(step, "loan"),
              book: ask.what.book,
              member: ask.what.member,
              due: instant.add(step.now, time_to_read()),
            ),
          ])
      }
    },
    ensures: [the_book_is_out()],
  )
}

fn the_book_is_out() -> Rule(
  fn(Change(Data), Ask(Caller, Borrow), Step) -> Bool,
) {
  tazuna.rule(fn(data: Change(Data), ask: Ask(Caller, Borrow), _step) {
    table.size(data.after.loans) == table.size(data.before.loans) + 1
    && table.get(data.after.loans, ask.what.book) != Error(Nil)
  })
}

fn give_back() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Member || ask.who == Staff },
    requires: [],
    events: fn(data: Data, ask: Ask(Caller, Id), _step) {
      use loan <- table.lookup(data.loans, ask.what, or: NotOut)
      Ok([Returned(loan: loan.id, book: ask.what)])
    },
    ensures: [],
  )
}

pub type Note {
  Note(book: Id, text: String)
}

fn write_note() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Staff },
    requires: [the_note_says_something()],
    events: fn(data: Data, ask: Ask(Caller, Note), _step) {
      use _loan <- table.lookup(data.loans, ask.what.book, or: NotOut)
      Ok([NoteWritten(ask.what.book, ask.what.text)])
    },
    ensures: [],
  )
}

fn the_note_says_something() -> Rule(fn(Note) -> Bool) {
  tazuna.rule(fn(note: Note) { note.text != "" })
}

fn book_is_due() -> Input(Data, Event) {
  tazuna.on_timer(
    rows: fn(data: Data) { data.loans },
    due: fn(loan: Loan) -> Option(Instant) {
      case loan.due {
        DueAt(at) -> Some(at)
        FoundOverdue -> None
      }
    },
    late_by: AtMost(duration.hours(1)),
    events: fn(_data, out: Row(Id, Loan), _step) {
      let Row(key: book, value: loan) = out
      [BecameOverdue(loan: loan.id, book:, member: loan.member)]
    },
  )
}

// Outputs

fn send_news() -> Output(Data, Event) {
  tazuna.send(
    to: topics.news(),
    messages: fn(event) {
      bag.from_list(case event {
        Lent(loan:, book:, member:, ..) -> [
          topics.BookLent(loan:, book:, member:),
        ]
        Returned(loan:, ..) -> [topics.BookReturned(loan:)]
        BecameOverdue(loan:, book:, member:) -> [
          topics.BookOverdue(loan:, book:, member:),
        ]
        NoteWritten(..) -> []
      })
    },
    promises: [returned_only_after_lent(), once_for_each_loan()],
  )
}

fn returned_only_after_lent() -> Rule(fn(News, Instant, Past) -> Bool) {
  tazuna.rule(fn(message, _sent_at, past) {
    case message {
      topics.BookReturned(loan:) -> was_lent(past, loan)
      topics.BookLent(..) | topics.BookOverdue(..) -> True
    }
  })
}

fn once_for_each_loan() -> Rule(fn(News, Instant, Past) -> Bool) {
  tazuna.rule(fn(message, _sent_at, past) {
    !was_said(past, topics.news(), message)
  })
}

fn was_lent(past: Past, loan: Id) -> Bool {
  bag.any(tazuna.history(past, topics.news()), satisfying: fn(earlier) {
    is_lent(earlier.message) && earlier.message.loan == loan
  })
}

fn is_lent(message: News) -> Bool {
  case message {
    topics.BookLent(..) -> True
    topics.BookReturned(..) | topics.BookOverdue(..) -> False
  }
}

fn is_over(lent: News, past: Past) -> Bool {
  bag.any(tazuna.history(past, topics.news()), satisfying: fn(later) {
    !is_lent(later.message) && later.message.loan == lent.loan
  })
}

// Always

fn a_book_that_is_out_was_told_as_lent() -> Rule(
  fn(Data, OwnPast(Event)) -> Bool,
) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    table.all(data.loans, satisfying: fn(book, loan) {
      was_said(
        own.shared,
        topics.news(),
        topics.BookLent(loan: loan.id, book:, member: loan.member),
      )
      && !was_said(own.shared, topics.news(), topics.BookReturned(loan.id))
    })
  })
}

fn found_overdue_means_told() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    table.all(data.loans, satisfying: fn(book, loan) {
      was_said(
        own.shared,
        topics.news(),
        topics.BookOverdue(loan: loan.id, book:, member: loan.member),
      )
      == { loan.due == FoundOverdue }
    })
  })
}

/// So its timer still runs, and early enough for the deadline.
fn a_loan_told_and_not_over_is_out() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    bag.all(tazuna.history(own.shared, topics.news()), satisfying: fn(told) {
      case told.message {
        topics.BookLent(loan:, book:, ..) ->
          is_over(told.message, own.shared)
          || waits_for(data, loan, book, instant.add(told.at, time_to_read()))
        topics.BookReturned(..) | topics.BookOverdue(..) -> True
      }
    })
  })
}

fn waits_for(data: Data, loan: Id, book: Id, latest: Instant) -> Bool {
  case table.get(data.loans, book) {
    Ok(Loan(id:, due: DueAt(at), ..)) ->
      id == loan && !instant.is_after(at, latest)
    Ok(Loan(due: FoundOverdue, ..)) | Error(Nil) -> False
  }
}

fn a_loan_is_of_one_book() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own: OwnPast(Event)) {
    table.all(data.loans, satisfying: fn(_book, one) {
      table.count(data.loans, where: fn(_other_book, other) {
        other.id == one.id
      })
      == 1
    })
  })
}

// Deadlines

fn overdue_within_a_day_unless_returned() -> Deadline(Past) {
  tazuna.deadline(
    after: topics.news(),
    by: fn(message, sent_at) {
      case message {
        topics.BookLent(..) -> Some(instant.add(sent_at, duration.days(15)))
        topics.BookReturned(..) | topics.BookOverdue(..) -> None
      }
    },
    done: fn(message, past) { is_over(message, past) },
  )
}

fn was_said(past: Past, topic: Topic(message), message: message) -> Bool {
  bag.any(tazuna.history(past, topic), satisfying: fn(said) {
    said.message == message
  })
}

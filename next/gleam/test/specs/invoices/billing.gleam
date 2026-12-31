//// Invoices of many lines, paid in parts: what is open of each and of all, against
//// the rows and against the past.
//// Each row keeps the total of its lines: with a sum over the lines inside the sum
//// over the rows, `prove` gives up on `issue`.

import gleam/list
import tazuna.{
  type Ask, type Id, type Input, type OwnPast, type Rule, type Service,
  type Step,
}
import tazuna/bag
import tazuna/table.{type Table}

pub type Data {
  Data(invoices: Table(Id, Invoice), open: Int)
}

pub type Invoice {
  Invoice(lines: List(Line), asked: Int, paid: Int)
}

pub type Line {
  Line(what: String, price: Int)
}

pub type Event {
  Issued(invoice: Id, lines: List(Line))
  Paid(invoice: Id, amount: Int)
}

pub type Caller {
  Clerk
}

pub type Money {
  Money(invoice: Id, amount: Int)
}

pub type Refusal {
  NoSuchInvoice
  TooMuch
}

pub fn service() -> Service {
  tazuna.service(
    "billing",
    start: Data(invoices: table.new(), open: 0),
    apply: apply,
    inputs: [issue(), pay()],
    outputs: [],
    always: [
      asked_is_the_total_of_the_lines(),
      never_more_paid_than_asked(),
      each_invoice_told_of_is_there(),
      paid_is_what_the_past_says(),
      the_open_is_that_of_the_rows(),
      the_open_is_what_was_asked_less_what_was_paid(),
      an_invoice_was_issued_with_its_lines(),
      what_the_rows_ask_is_what_was_asked(),
    ],
    deadlines: [],
    own_deadlines: [],
  )
}

fn apply(data: Data, event: Event) -> Data {
  case event {
    Issued(invoice:, lines:) ->
      Data(
        invoices: table.insert(
          data.invoices,
          invoice,
          Invoice(lines, total(lines), 0),
        ),
        open: data.open + total(lines),
      )
    Paid(invoice:, amount:) ->
      case table.get(data.invoices, invoice) {
        Ok(row) ->
          Data(
            invoices: table.insert(
              data.invoices,
              invoice,
              Invoice(..row, paid: row.paid + amount),
            ),
            open: data.open - amount,
          )
        Error(Nil) -> data
      }
  }
}

fn total(lines: List(Line)) -> Int {
  bag.sum(bag.from_list(lines), of: fn(line) { line.price })
}

fn issue() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Clerk },
    requires: [no_price_below_zero()],
    events: fn(_data: Data, ask: Ask(Caller, List(Line)), step: Step) -> Result(
      List(Event),
      Refusal,
    ) {
      Ok([Issued(tazuna.new_id(step, "invoice"), ask.what)])
    },
    ensures: [],
  )
}

fn pay() -> Input(Data, Event) {
  tazuna.on_command(
    allows: fn(ask) { ask.who == Clerk },
    requires: [an_amount_is_above_zero()],
    events: fn(data: Data, ask: Ask(Caller, Money), _step) {
      case table.get(data.invoices, ask.what.invoice) {
        Ok(row) ->
          case row.paid + ask.what.amount <= total(row.lines) {
            True -> Ok([Paid(ask.what.invoice, ask.what.amount)])
            False -> Error(TooMuch)
          }
        Error(Nil) -> Error(NoSuchInvoice)
      }
    },
    ensures: [],
  )
}

fn no_price_below_zero() -> Rule(fn(List(Line)) -> Bool) {
  tazuna.rule(fn(lines) { list.all(lines, fn(line: Line) { line.price >= 0 }) })
}

fn an_amount_is_above_zero() -> Rule(fn(Money) -> Bool) {
  tazuna.rule(fn(money: Money) { money.amount > 0 })
}

fn asked_is_the_total_of_the_lines() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.invoices, satisfying: fn(_invoice, row) {
      row.asked == total(row.lines)
    })
  })
}

fn never_more_paid_than_asked() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) {
    table.all(data.invoices, satisfying: fn(_invoice, row) {
      row.paid <= total(row.lines)
    })
  })
}

fn each_invoice_told_of_is_there() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    bag.all(own.events, satisfying: fn(event) {
      case event.message {
        Issued(invoice:, ..) | Paid(invoice:, ..) ->
          table.get(data.invoices, invoice) != Error(Nil)
      }
    })
  })
}

fn paid_is_what_the_past_says() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    table.all(data.invoices, satisfying: fn(invoice, row) {
      row.paid
      == bag.sum(own.events, of: fn(event) {
        case event.message {
          Paid(invoice: this, amount:) if this == invoice -> amount
          _ -> 0
        }
      })
    })
  })
}

fn the_open_is_that_of_the_rows() -> Rule(fn(Data, OwnPast(Event)) -> Bool) {
  tazuna.rule(fn(data: Data, _own) {
    data.open
    == bag.sum(table.values(data.invoices), of: fn(row) { row.asked - row.paid })
  })
}

fn the_open_is_what_was_asked_less_what_was_paid() -> Rule(
  fn(Data, OwnPast(Event)) -> Bool,
) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    let asked =
      bag.sum(own.events, of: fn(event) {
        case event.message {
          Issued(lines:, ..) -> total(lines)
          Paid(..) -> 0
        }
      })
    let paid =
      bag.sum(own.events, of: fn(event) {
        case event.message {
          Issued(..) -> 0
          Paid(amount:, ..) -> amount
        }
      })
    data.open == asked - paid
  })
}

fn an_invoice_was_issued_with_its_lines() -> Rule(
  fn(Data, OwnPast(Event)) -> Bool,
) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    bag.all(own.events, satisfying: fn(event) {
      case event.message {
        Issued(invoice:, lines:) ->
          case table.get(data.invoices, invoice) {
            Ok(row) -> row.lines == lines
            Error(Nil) -> False
          }
        Paid(..) -> True
      }
    })
  })
}

fn what_the_rows_ask_is_what_was_asked() -> Rule(
  fn(Data, OwnPast(Event)) -> Bool,
) {
  tazuna.rule(fn(data: Data, own: OwnPast(Event)) {
    bag.sum(table.keys(data.invoices), of: fn(invoice) {
      bag.sum(own.events, of: fn(event) {
        case event.message {
          Issued(invoice: this, lines:) if this == invoice -> total(lines)
          _ -> 0
        }
      })
    })
    == bag.sum(own.events, of: fn(event) {
      case event.message {
        Issued(lines:, ..) -> total(lines)
        Paid(..) -> 0
      }
    })
  })
}

//// The sample specs as they are and each with one mistake, and which rules
//// have to break by it, a line for each as `next-prove` and `next-explore`
//// read it:
////
////     gleam run -m tries -- build/tries.jsonl
////
//// `next-explore` is asked of those in `test/deep` too, whose mistakes sit
//// many steps deep:
////
////     gleam run -m tries -- deep build/deep.jsonl

import gleam/int
import gleam/io
import gleam/list
import gleam/result
import gleam/string
import simplifile
import tazuna/internal/project
import tazuna/internal/syntax.{type Source, Source}

/// Which spec and what is changed in it. The rules were written down before it
/// was run, but for those marked as wrong first.
type Try {
  Try(
    name: String,
    /// Where its modules are, and the one that has the `spec` function.
    at: String,
    root: String,
    changes: List(Change),
    breaks: List(String),
    /// Those of them that should hold all the same: no run is foreseen to break
    /// one, and what is missing is another rule to prove it with.
    holds: List(String),
    /// What no run shows, as the spec gives it to nobody.
    unshown: List(String),
    /// Which rules hold only if one that breaks does, as `next-prove` says it.
    rests: List(String),
  )
}

/// In this module of the spec, one place that reads `old`.
type Change {
  Change(module: String, old: String, new: String)
}

fn right(spec: String) -> Try {
  planted(name: spec, spec:, changes: [], breaks: [])
}

fn planted(
  name name: String,
  spec spec: String,
  changes changes: List(Change),
  breaks breaks: List(String),
) -> Try {
  let at = "specs/" <> spec <> "/"
  Try(
    name:,
    at:,
    root: "spec",
    changes:,
    breaks:,
    holds: [],
    unshown: [],
    rests: [],
  )
}

/// What holds only if other rules do, each with those.
fn resting(try: Try, rests: List(#(String, List(String)))) -> Try {
  let rests =
    list.map(rests, fn(r) { r.0 <> " rests on " <> string.join(r.1, ", ") })
  Try(..try, rests:)
}

fn but_true(try: Try, holds: List(String)) -> Try {
  Try(..try, holds:)
}

fn without(module: String, rule: String) -> Change {
  Change(module, "      " <> rule <> "(),\n", "")
}

fn all() -> List(Try) {
  list.flatten([
    to_do(),
    charge(),
    library(),
    sign(),
    lease(),
    stock(),
    clinic(),
    ledger(),
  ])
}

fn to_do() -> List(Try) {
  let change = fn(name, old, new, breaks) {
    planted("to_do: " <> name, "to_do", [Change("tasks", old, new)], breaks)
  }
  let in_time = "todo: deadline an_added_task_is_reminded_or_done_in_time"
  let waits = "todo: always an_added_task_waits_or_is_settled"
  let is_open = "todo: ensures add.the_new_task_is_open"
  let due_in = "remind_at: instant.add(step.now, time_to_remind())"
  [
    right("to_do"),
    right("tasks"),
    planted(
      "tasks, as it was written",
      "tasks",
      [Change("todo_list", ", an_added_task_waits_or_is_settled()]", "]")],
      [in_time],
    )
      |> but_true([in_time]),
    change(
      "the reminder is two hours ahead",
      due_in,
      "remind_at: instant.add(step.now, duration.hours(2))",
      [waits, is_open],
    )
      |> resting([
        #("todo: deadline an_added_task_is_reminded_or_done_in_time", [
          "todo: always an_added_task_waits_or_is_settled",
        ]),
      ]),
    change(
      "the reminder was due an hour ago",
      due_in,
      "remind_at: instant.add(step.now, duration.hours(-1))",
      [waits, is_open, "todo: remind is too late"],
    )
      |> resting([
        #("todo: deadline an_added_task_is_reminded_or_done_in_time", [
          "todo: always an_added_task_waits_or_is_settled",
        ]),
      ]),
    change(
      "complete leaves the row",
      "Completed(task:) -> Data(tasks: table.delete(data.tasks, task))",
      "Completed(..) -> data",
      ["todo: ensures complete.the_task_is_gone"],
    ),
    change(
      "a reminded task still waits",
      "Reminded(task:, title:) ->
      Data(tasks: table.insert(data.tasks, task, Task(title:, reminder: Sent)))",
      "Reminded(..) -> data",
      ["todo: time can go on"],
    ),
    change(
      "an empty title is let in",
      "requires: [title_is_not_empty()]",
      "requires: []",
      ["todo: always no_title_is_empty"],
    ),
    change(
      "the deadline is a minute shorter",
      "duration.add(time_to_remind(), lateness())",
      "time_to_remind()",
      [in_time],
    ),
  ]
}

fn charge() -> List(Try) {
  let try = fn(name, changes, breaks) {
    planted("charge: " <> name, "charge", changes, breaks)
  }
  let change = fn(name, old, new, breaks) {
    try(name, [Change("payments", old, new)], breaks)
  }
  let in_time = "payments: deadline each_charge_is_answered_in_ten_minutes"
  let once = "payments: promise card_orders.one_card_order_for_an_order"
  let stands = "payments: always each_order_stands_as_was_told"
  let heard = "payments: always a_card_reply_heard_settled_its_order"
  [
    right("charge"),
    change(
      "six minutes to answer",
      "instant.add(sent_at, duration.minutes(10))",
      "instant.add(sent_at, duration.minutes(6))",
      [in_time],
    ),
    change(
      "what is settled is not kept",
      "ChargeSettled(order:, ..) ->
      Data(orders: table.insert(data.orders, order, Settled))",
      "ChargeSettled(..) -> data",
      [stands, heard],
    )
      |> resting([
        #("payments: always a_charge_heard_is_answered_or_waits_in_time", [
          "payments: always each_order_stands_as_was_told",
        ]),
        #("payments: promise charge_replies.only_what_was_asked", [
          "payments: always each_order_stands_as_was_told",
        ]),
        #("payments: promise charge_replies.one_reply_for_a_charge", [
          "payments: always each_order_stands_as_was_told",
        ]),
        #("payments: deadline each_charge_is_answered_in_ten_minutes", [
          "payments: always each_order_stands_as_was_told",
          "payments: always a_card_reply_heard_settled_its_order",
        ]),
      ]),
    change(
      "a charge heard again is asked again",
      "Ok(_) -> []
        Error(Nil) -> [ChargeAsked(",
      "_ -> [ChargeAsked(",
      [once, stands, heard],
    )
      |> resting([
        #("payments: promise charge_replies.only_what_was_asked", [
          "payments: always each_order_stands_as_was_told",
        ]),
        #("payments: promise charge_replies.one_reply_for_a_charge", [
          "payments: always each_order_stands_as_was_told",
        ]),
        #("payments: deadline each_charge_is_answered_in_ten_minutes", [
          "payments: always each_order_stands_as_was_told",
          "payments: always a_card_reply_heard_settled_its_order",
        ]),
      ]),
    try(
      "orders asks twice",
      [
        Change(
          "orders",
          "[Charge(order:, amount:)]",
          "[Charge(order:, amount:), Charge(order:, amount:)]",
        ),
      ],
      ["orders: promise charges.one_charge_for_an_order"],
    )
      |> resting([
        #("payments: always a_charge_heard_is_answered_or_waits_in_time", [
          "orders: promise charges.one_charge_for_an_order",
        ]),
        #("payments: deadline each_charge_is_answered_in_ten_minutes", [
          "orders: promise charges.one_charge_for_an_order",
        ]),
      ]),
    try(
      "no rule says that a charge waits",
      [without("payments", "a_charge_heard_is_answered_or_waits_in_time")],
      [in_time],
    )
      |> but_true([in_time]),
    // Wrong first: a reply heard for an order that is not known settles
    // nothing, which was not seen.
    try(
      "no rule says that an order told of is known",
      [without("payments", "each_order_told_of_is_known")],
      [once, stands, heard],
    )
      |> but_true([once, stands, heard])
      |> resting([
        #("payments: always a_charge_heard_is_answered_or_waits_in_time", [
          "payments: always each_order_stands_as_was_told",
        ]),
        #("payments: promise charge_replies.only_what_was_asked", [
          "payments: always each_order_stands_as_was_told",
        ]),
        #("payments: promise charge_replies.one_reply_for_a_charge", [
          "payments: always each_order_stands_as_was_told",
        ]),
        #("payments: deadline each_charge_is_answered_in_ten_minutes", [
          "payments: always each_order_stands_as_was_told",
          "payments: always a_card_reply_heard_settled_its_order",
        ]),
      ]),
    // Wrong first: with the promise of the card company replaced, it may also
    // reply to what nobody asked.
    try(
      "the card company replies once in five minutes",
      [
        Change(
          "spec",
          "        only_what_was_asked(),
        one_reply_for_an_order(),
",
          "one_reply_in_five_minutes()",
        ),
        Change(
          "spec",
          "fn answers_in_five_minutes() ->",
          "fn one_reply_in_five_minutes() -> Rule(fn(CardReply, Instant, Past) -> Bool) {
  tazuna.rule(fn(_reply, now, past) {
    bag.all(tazuna.history(past, topics.card_replies()), satisfying: fn(sent) {
      instant.is_after(now, instant.add(sent.at, duration.minutes(5)))
    })
  })
}

fn answers_in_five_minutes() ->",
        ),
      ],
      [heard, "card_company: deadline answers_in_five_minutes"],
    )
      |> resting([
        #("payments: deadline each_charge_is_answered_in_ten_minutes", [
          "payments: always a_card_reply_heard_settled_its_order",
          "card_company: deadline answers_in_five_minutes",
        ]),
      ]),
  ]
}

fn library() -> List(Try) {
  let try = fn(name, change, breaks) {
    planted("library: " <> name, "library", [change], breaks)
  }
  let lending = fn(name, old, new, breaks) {
    try(name, Change("lending", old, new), breaks)
  }
  let mail = fn(name, old, new, breaks) {
    try(name, Change("mail", old, new), breaks)
  }
  let in_time = "lending: deadline overdue_within_a_day_unless_returned"
  let told_as_lent = "lending: always a_book_that_is_out_was_told_as_lent"
  let is_out = "lending: always a_loan_told_and_not_over_is_out"
  let one_letter = "mail: promise letters.one_letter_for_a_loan"
  [
    right("library"),
    lending(
      "a returned book stays out",
      "Returned(book:, ..) -> Data(loans: table.delete(data.loans, book))",
      "Returned(..) -> data",
      [told_as_lent],
    )
      |> resting([
        #("lending: promise news.returned_only_after_lent", [
          "lending: always a_book_that_is_out_was_told_as_lent",
        ]),
        #("lending: promise news.once_for_each_loan", [
          "lending: always a_book_that_is_out_was_told_as_lent",
        ]),
      ]),
    lending(
      "an overdue book is not marked",
      "BecameOverdue(book:, ..) ->
      change_loan(data, book, fn(loan) { Loan(..loan, due: FoundOverdue) })",
      "BecameOverdue(..) -> data",
      ["lending: time can go on", "lending: always found_overdue_means_told"],
    )
      |> resting([
        #("lending: promise news.once_for_each_loan", [
          "lending: always found_overdue_means_told",
        ]),
      ]),
    lending(
      "overdue is said twice",
      "BecameOverdue(loan:, book:, member:) -> [",
      "BecameOverdue(loan:, book:, member:) -> [
          topics.BookOverdue(loan:, book:, member:),",
      ["lending: promise news.once_for_each_loan"],
    ),
    lending(
      "a book that is out is lent",
      "Ok(_) -> Error(AlreadyOut)
        Error(Nil) ->",
      "_ ->",
      [is_out, "lending: ensures borrow.the_book_is_out"],
    )
      |> resting([
        #("lending: deadline overdue_within_a_day_unless_returned", [
          "lending: always a_loan_told_and_not_over_is_out",
        ]),
      ]),
    lending(
      "a loan is of sixteen days",
      "due: instant.add(step.now, time_to_read())",
      "due: instant.add(step.now, duration.days(16))",
      [is_out],
    )
      |> resting([
        #("lending: deadline overdue_within_a_day_unless_returned", [
          "lending: always a_loan_told_and_not_over_is_out",
        ]),
      ]),
    lending("overdue within no time", "duration.days(15)", "duration.days(14)", [
      in_time,
    ]),
    planted(
      "library: nothing is ever returned",
      "library",
      [
        Change(
          "lending",
          "promises: [returned_only_after_lent(), ",
          "promises: [nothing_is_returned(), returned_only_after_lent(), ",
        ),
        Change(
          "lending",
          "fn was_lent(",
          "fn nothing_is_returned() -> Rule(fn(News, Instant, Past) -> Bool) {
  tazuna.rule(fn(message, _sent_at, _past) {
    case message {
      topics.BookReturned(..) -> False
      _ -> True
    }
  })
}

fn was_lent(",
        ),
      ],
      ["lending: promise news.nothing_is_returned"],
    ),
    try(
      "no rule says that a loan is out",
      without("lending", "a_loan_told_and_not_over_is_out"),
      [in_time],
    )
      |> but_true([in_time]),
    try(
      "no rule says that a loan is of one book",
      without("lending", "a_loan_is_of_one_book"),
      [told_as_lent],
    )
      |> but_true([told_as_lent])
      |> resting([
        #("lending: promise news.returned_only_after_lent", [
          "lending: always a_book_that_is_out_was_told_as_lent",
        ]),
        #("lending: promise news.once_for_each_loan", [
          "lending: always a_book_that_is_out_was_told_as_lent",
        ]),
      ]),
    mail(
      "a letter for each time it is heard",
      "Ok(Nil) -> []
            Error(Nil) ->",
      "_ ->",
      [one_letter],
    ),
    mail(
      "letters are not remembered",
      "let LetterNeeded(loan:, ..) = event
  Data(written: table.insert(data.written, loan, Nil))",
      "let LetterNeeded(..) = event
  data",
      ["mail: always a_loan_is_remembered_when_its_letter_left"],
    )
      |> resting([
        #("mail: always overdue_heard_means_a_letter", [
          "mail: always a_loan_is_remembered_when_its_letter_left",
        ]),
        #("mail: promise letters.one_letter_for_a_loan", [
          "mail: always a_loan_is_remembered_when_its_letter_left",
        ]),
        #("mail: deadline a_letter_within_five_minutes_of_overdue", [
          "mail: always a_loan_is_remembered_when_its_letter_left",
        ]),
      ]),
    mail(
      "news is heard six minutes late",
      "AtMost(duration.minutes(5))",
      "AtMost(duration.minutes(6))",
      ["mail: deadline a_letter_within_five_minutes_of_overdue"],
    ),
    mail(
      "a letter for a book that came back",
      "topics.BookLent(..) | topics.BookReturned(..) -> []",
      "topics.BookReturned(loan:) -> [LetterNeeded(loan, loan, loan)]
        topics.BookLent(..) -> []",
      ["mail: promise letters.only_for_an_overdue_book", one_letter],
    ),
  ]
}

fn sign() -> List(Try) {
  let change = fn(name, old, new, breaks) {
    planted("sign" <> name, "sign", [Change("branches", old, new)], breaks)
  }
  let goes_up = "branches: promise signs.numbers_go_up"
  let count = "no_number_told_is_above_the_count"
  [
    right("sign"),
    change(", as it was written", "[" <> count <> "()]", "[]", [goes_up])
      |> but_true([goes_up]),
    change(": the number stays", "last + 1", "last", [goes_up]),
    change(
      ": the number is not kept",
      "let Turned(branch:, number:, ..) = event
  Data(turns: table.insert(data.turns, branch, number))",
      "let Turned(..) = event
  data",
      ["branches: always " <> count],
    )
      |> resting([
        #("branches: promise signs.numbers_go_up", [
          "branches: always no_number_told_is_above_the_count",
        ]),
      ]),
  ]
}

fn lease() -> List(Try) {
  let change = fn(name, old, new, breaks) {
    planted("lease" <> name, "lease", [Change("leases", old, new)], breaks)
  }
  let devices = fn(name, promises, breaks) {
    planted(
      "lease: " <> name,
      "lease",
      [
        Change("spec", "promises: [numbers_go_up()]", promises),
        Change(
          "spec",
          "deadlines: []",
          "deadlines: [renewed_within_a_minute()]",
        ),
        Change(
          "spec",
          "fn numbers_go_up() ->",
          "fn renewed_within_a_minute() -> tazuna.Deadline(Past) {
  tazuna.deadline(
    after: topics.renewals(),
    by: fn(_renewal, sent_at) {
      option.Some(instant.add(sent_at, duration.minutes(1)))
    },
    done: fn(renewal: Renewal, past) {
      bag.any(tazuna.history(past, topics.renewals()), satisfying: fn(sent) {
        sent.message.lease == renewal.lease
        && sent.message.number > renewal.number
      })
    },
  )
}

fn numbers_stay_below_ten() -> Rule(fn(Renewal, Instant, Past) -> Bool) {
  tazuna.rule(fn(renewal: Renewal, _sent_at, _past) { renewal.number < 10 })
}

fn numbers_go_up() ->",
        ),
        Change(
          "spec",
          "import tazuna/bag\n",
          "import gleam/option\nimport tazuna/bag\nimport tazuna/duration\n",
        ),
      ],
      breaks,
    )
  }
  let waits = "leases: always a_renewal_heard_is_over_or_ends_in_time"
  let known = "what_was_heard_is_known"
  [
    right("lease"),
    change(
      ", as it was written",
      "!instant.is_before(now, instant.add(sent.at, duration.minutes(5)))",
      "instant.is_after(now, instant.add(sent.at, duration.minutes(5)))",
      ["leases: promise endings.no_renewed_lease_ends"],
    ),
    change(
      ": it ends after four minutes",
      "instant.add(step.now, duration.minutes(5))",
      "instant.add(step.now, duration.minutes(4))",
      [waits],
    )
      |> resting([
        #("leases: promise endings.no_renewed_lease_ends", [
          "leases: always a_renewal_heard_is_over_or_ends_in_time",
        ]),
        #("leases: deadline a_silent_lease_ends_in_seven_minutes", [
          "leases: always a_renewal_heard_is_over_or_ends_in_time",
        ]),
      ]),
    change(
      ": six minutes to end",
      "duration.minutes(7)",
      "duration.minutes(6)",
      ["leases: deadline a_silent_lease_ends_in_seven_minutes"],
    ),
    change(
      ": an ended lease stays",
      "Ended(lease:) -> Data(..data, ends: table.delete(data.ends, lease))",
      "Ended(..) -> data",
      ["leases: time can go on"],
    ),
    change(
      ": an old renewal counts",
      "        Ok(known) if known >= renewal.number -> []\n",
      "",
      ["leases: always " <> known, waits],
    )
      |> resting([
        #("leases: promise endings.no_renewed_lease_ends", [
          "leases: always a_renewal_heard_is_over_or_ends_in_time",
        ]),
        #("leases: deadline a_silent_lease_ends_in_seven_minutes", [
          "leases: always a_renewal_heard_is_over_or_ends_in_time",
        ]),
      ]),
    planted(
      "lease: no rule says that what was heard is known",
      "lease",
      [without("leases", known)],
      [waits],
    )
      |> but_true([waits])
      |> resting([
        #("leases: promise endings.no_renewed_lease_ends", [
          "leases: always a_renewal_heard_is_over_or_ends_in_time",
        ]),
        #("leases: deadline a_silent_lease_ends_in_seven_minutes", [
          "leases: always a_renewal_heard_is_over_or_ends_in_time",
        ]),
      ]),
    // Wrong first: no message was found, since no pick made a renewal with the
    // next number.
    // They owe it for ever, so no lease is ever silent: all rules hold, and what
    // they say of the end of a lease is of nothing.
    Try(
      ..devices(
        "devices owe the next renewal",
        "promises: [numbers_go_up()]",
        [],
      ),
      unshown: [
        "leases: event Ended",
        "leases: message endings.LeaseEnded",
      ],
    ),
    devices(
      "devices owe the next renewal and run out of numbers",
      "promises: [numbers_go_up(), numbers_stay_below_ten()]",
      ["devices: deadline renewed_within_a_minute"],
    ),
  ]
}

fn stock() -> List(Try) {
  let change = fn(name, changes, breaks) {
    let changes =
      list.map(changes, fn(c: #(_, _)) { Change("stock", c.0, c.1) })
    planted("stock: " <> name, "stock", changes, breaks)
  }
  let less = "stock: always never_less_than_nothing"
  [
    right("stock"),
    change(
      "each line is looked at alone",
      [
        #("left >= amount_of(ask.what, line.item)", "left >= line.amount"),
      ],
      [less],
    ),
    change(
      "a delivery of any amount",
      [
        #(
          "requires: [no_amount_below_one()],
    events: fn(_data, ask: Ask(Caller, List(Line)), _step)",
          "requires: [],
    events: fn(_data, ask: Ask(Caller, List(Line)), _step)",
        ),
      ],
      [less],
    ),
    change(
      "an order takes nothing, which no rule forbids",
      [
        #(
          "left - amount_of(lines, item)
        })
      Data(left:, ",
          "left - amount_of(lines, item)
        })
      Data(left: data.left, ",
        ),
      ],
      [],
    ),
    change(
      "an order reserves one item",
      [
        #("promises: []", "promises: [an_order_reserves_one_item()]"),
        #(
          "// Always\n",
          "fn an_order_reserves_one_item() -> Rule(
  fn(topics.Reserved, Instant, Past) -> Bool,
) {
  tazuna.rule(fn(new: topics.Reserved, _sent_at, past) {
    bag.all(tazuna.history(past, topics.reservations()), satisfying: fn(sent) {
      sent.message.order != new.order || sent.message.item == new.item
    })
  })
}

// Always\n",
        ),
        #("type OwnPast,", "type OwnPast, type Past,"),
        #(
          "import tazuna/table",
          "import tazuna/instant.{type Instant}\nimport tazuna/table",
        ),
      ],
      ["stock: promise reservations.an_order_reserves_one_item"],
    ),
  ]
}

fn clinic() -> List(Try) {
  let try = fn(name, changes, breaks) {
    planted("clinic" <> name, "clinic", changes, breaks)
  }
  let appointments = fn(name, old, new, breaks) {
    try(name, [Change("appointments", old, new)], breaks)
  }
  let reminders = fn(name, old, new, breaks) {
    try(name, [Change("reminders", old, new)], breaks)
  }
  let after = "appointments: promise news.ended_only_after_booked"
  let once = "appointments: promise news.ends_at_most_once"
  let settled = "appointments: deadline settled_within_a_day_after_its_time"
  let texted =
    "reminders: deadline a_missed_patient_is_texted_or_skipped_in_time"
  [
    right("clinic"),
    try(
      ", as it was written",
      [
        without("appointments", "each_appointment_stands_as_was_told"),
        without("appointments", "each_booking_told_is_known"),
        without("appointments", "no_number_told_is_above_the_count"),
        without("reminders", "a_missed_one_heard_is_settled"),
        without("reminders", "an_appointment_seen_is_settled"),
      ],
      [
        after,
        once,
        "appointments: promise signs.numbers_go_up",
        settled,
        texted,
      ],
    )
      |> but_true([
        after,
        once,
        "appointments: promise signs.numbers_go_up",
        settled,
        texted,
      ]),
    appointments(
      ": a time in the past is booked",
      "unless: instant.is_after(ask.what.at, step.now)",
      "unless: True",
      ["appointments: time_went_by is too late"],
    ),
    appointments(
      ": anything is cancelled",
      "use appointment <- result.try(awaited(data, ask.what))
      let may_cancel =
        ask.who == Desk || ask.who == Patient(appointment.patient)
      use <- refuse(unless: may_cancel, with: NotYours)
",
      "",
      [after, once],
    ),
    appointments(
      ": patients are compared, not doctors",
      "other.doctor == one.doctor",
      "other.patient == one.patient",
      ["appointments: always one_patient_at_a_time"],
    ),
    appointments(
      ": missed after a day",
      "instant.add(a.at, duration.hours(1))",
      "instant.add(a.at, duration.hours(24))",
      [settled],
    ),
    appointments(
      ": silence of the insurer changes nothing",
      "[Cancelled(row.key)]",
      "[]",
      ["appointments: time can go on"],
    ),
    try(
      ": no rule says that a booking is known",
      [without("appointments", "each_booking_told_is_known")],
      [settled],
    )
      |> but_true([settled]),
    reminders(
      ": four minutes to text",
      "duration.minutes(10)",
      "duration.minutes(4)",
      [texted],
    ),
    reminders(
      ": who was texted is forgotten",
      "TextNeeded(appointment:, ..) | TextSkipped(appointment:) ->
      Data(..data, seen: table.insert(data.seen, appointment, Nil))",
      "TextNeeded(..) | TextSkipped(..) -> data",
      ["reminders: always an_appointment_with_a_text_was_seen"],
    )
      |> resting([
        #("reminders: promise texts.one_text_for_an_appointment", [
          "reminders: always an_appointment_with_a_text_was_seen",
        ]),
      ]),
    try(
      ": no rule says that one seen is settled",
      [without("reminders", "an_appointment_seen_is_settled")],
      ["reminders: always a_missed_one_heard_is_settled"],
    )
      |> but_true(["reminders: always a_missed_one_heard_is_settled"])
      |> resting([
        #("reminders: deadline a_missed_patient_is_texted_or_skipped_in_time", [
          "reminders: always a_missed_one_heard_is_settled",
        ]),
      ]),
  ]
}

/// In a style unlike the others': pipes, `use`, constants, helpers in another
/// module.
fn ledger() -> List(Try) {
  [
    Try(..right("ledger"), unshown: [
      "ledger: answer open: Error(Invalid)",
      "ledger: answer open: Error(Blocked)",
      "ledger: answer transfer: Ok",
      "ledger: answer freeze: Error(Blocked)",
      "ledger: event Deposited",
      "ledger: event Moved",
      "ledger: event Finished",
      "ledger: message bank_orders.BankOrder",
      "ledger: acts on bank_answers.BankAnswer",
    ]),
    planted(
      "ledger: no rule says that an amount is above nothing",
      "ledger",
      [without("spec", "each_transfer_moves_something")],
      ["ledger: always no_balance_is_negative"],
    )
      |> but_true(["ledger: always no_balance_is_negative"]),
    planted(
      "ledger: an amount below nothing is let in",
      "ledger",
      [Change("spec", "fn(l) { l.amount > 0 }", "fn(l) { l.amount > -5 }")],
      // Wrong first: `no_balance_is_negative` holds as long as the other rule does.
      [
        "ledger: always each_transfer_moves_something",
        "ledger: promise bank_orders.amounts_are_positive",
      ],
    )
      |> resting([
        #("ledger: always no_balance_is_negative", [
          "ledger: always each_transfer_moves_something",
        ]),
      ]),
  ]
}

/// Small specs of other fields, each with a mistake that needs many steps, an
/// order of messages, a copy, a late one, two rows that meet, or a number that
/// must be hit. What a run finds was written down before the search was made.
fn deep() -> List(Try) {
  let right = fn(name) {
    let at = "deep/"
    Try(
      name:,
      at:,
      root: name,
      changes: [],
      breaks: [],
      holds: [],
      unshown: [],
      rests: [],
    )
  }
  let wrong = fn(name, what, old, new, breaks) {
    let try = right(name)
    let changes = [Change(name, old, new)]
    Try(..try, name: name <> ": " <> what, changes:, breaks: [breaks])
  }
  [
    right("gate"),
    wrong(
      "gate",
      "one more gets in",
      "data.inside < 12",
      "data.inside <= 12",
      "gate: always no_more_than_twelve",
    ),
    right("safe"),
    wrong(
      "safe",
      "the last number is another one",
      "_ -> 35",
      "_ -> 36",
      "safe: ensures press.no_wrong_number_opens",
    ),
    right("parcels"),
    wrong(
      "parcels",
      "the last one heard counts",
      "        Ok(known) if known.number >= seen.number -> []\n",
      "",
      "parcels: always the_last_one_is_known",
    ),
    right("quotes"),
    wrong(
      "quotes",
      "a late price is taken",
      "Ok(Waiting(..)) -> [Answered(",
      "Ok(Waiting(..)) | Ok(GivenUp) -> [Answered(",
      "quotes: always what_was_given_up_stays",
    ),
    right("votes"),
    wrong(
      "votes",
      "a copy counts again",
      "Ok(Nil) -> []",
      "Ok(Nil) -> [Counted(vote)]",
      "tally: always each_vote_counts_once",
    ),
    right("rooms"),
    wrong(
      "rooms",
      "a stay around another one is not seen",
      " || meet(new, old)",
      "",
      "rooms: always one_stay_at_a_time",
    ),
    Try(..right("points"), unshown: [
      "points: answer use_coupon: Ok",
      "points: event CouponUsed",
    ]),
    wrong(
      "points",
      "a prize gives points",
      "Data(total: 0, prizes: data.prizes + 1)",
      "Data(total: 1000, prizes: data.prizes + 1)",
      "points: always the_total_is_below_a_thousand",
    ),
    right("papers"),
    wrong(
      "papers",
      "who has read it stays",
      "          readers: table.new(),\n        )",
      "        )",
      "papers: always two_have_read_what_is_out",
    ),
    right("pump"),
    wrong(
      "pump",
      "it starts again at once",
      "True -> Error(TooSoon)",
      "True -> Ok([dosed(step)])",
      "pump: always no_five_doses_in_two_hours",
    ),
    right("friends"),
    wrong(
      "friends",
      "two that cross are friends twice",
      "True, True -> Error(Again)",
      "True, True -> Ok([Agreed(pair)])",
      "friends: always nobody_is_a_friend_twice",
    ),
  ]
}

/// One spec with edits that change no question, and with one that changes a few.
fn kept() -> List(Try) {
  let try = fn(name, module, old, new) {
    planted("kept: " <> name, "charge", [Change(module, old, new)], [])
  }
  [
    planted("kept: at first", "charge", [], []),
    try(
      "a comment",
      "orders",
      "// Inputs\n",
      "// Inputs, of which\n\n// more\n",
    ),
    try(
      "a function moved",
      "spec",
      "fn only_what_was_asked() ->",
      "pub fn nobody_calls_it() -> Nil {
  Nil
}

fn only_what_was_asked() ->",
    ),
    try(
      "a variable renamed",
      "orders",
      "fn(_data, ask: Ask(Caller, Int), step: Step) {
      Ok([Placed(tazuna.new_id(step, \"order\"), ask.what)])",
      "fn(_data, asked: Ask(Caller, Int), at: Step) {
      Ok([Placed(tazuna.new_id(at, \"order\"), asked.what)])",
    ),
    planted(
      "kept: a function renamed",
      "charge",
      [
        Change(
          "spec",
          "        only_what_was_asked(),",
          "        only_asked(),",
        ),
        Change("spec", "fn only_what_was_asked() ->", "fn only_asked() ->"),
      ],
      [],
    ),
    try("another amount", "orders", "amount > 0", "amount > 1"),
  ]
}

/// The module with each change made in the one place that it names.
fn changed(source: Source, try: Try) -> Source {
  use source, change <- list.fold(try.changes, source)
  case source.module == try.at <> change.module {
    False -> source
    True ->
      case string.split(source.text, change.old) {
        [before, after] -> Source(..source, text: before <> change.new <> after)
        parts -> {
          let times = int.to_string(list.length(parts) - 1)
          let why = " has this " <> times <> " times, not once:\n"
          panic as { try.name <> ": " <> source.path <> why <> change.old }
        }
      }
  }
}

fn written(try: Try) -> String {
  let find = project.find(["src", "test"])
  let find = fn(module) { find(module) |> result.map(changed(_, try)) }
  case syntax.read(find, try.at <> try.root) {
    Ok(program) ->
      // No name has a sign that JSON escapes.
      "{\"name\":\""
      <> try.name
      <> "\",\"breaks\":"
      <> texts(try.breaks)
      <> ",\"holds\":"
      <> texts(try.holds)
      <> ",\"unshown\":"
      <> texts(try.unshown)
      <> ",\"rests\":"
      <> texts(try.rests)
      <> ",\"program\":"
      <> program
      <> "}\n"
    Error(findings) -> panic as { try.name <> string.inspect(findings) }
  }
}

fn texts(all: List(String)) -> String {
  "[" <> string.join(list.map(all, fn(b) { "\"" <> b <> "\"" }), ",") <> "]"
}

type Charlist

@external(erlang, "init", "get_plain_arguments")
fn arguments() -> List(Charlist)

@external(erlang, "unicode", "characters_to_binary")
fn text(of: Charlist) -> String

pub fn main() -> Nil {
  let assert #(tries, [out]) = case list.map(arguments(), text) {
    ["deep", ..rest] -> #(deep(), rest)
    ["kept", ..rest] -> #(kept(), rest)
    rest -> #(all(), rest)
  }
  let assert Ok(Nil) =
    simplifile.write(out, string.concat(list.map(tries, written)))
  io.println(int.to_string(list.length(tries)) <> " specs written")
}

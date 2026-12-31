import Next.Meaning.Samples.ToDo
import Next.Meaning.Samples.Charge
import Next.Questions.Samples.Library
import Next.Questions.Samples.Sign
import Next.Questions.Samples.Lease
import Next.Questions.Samples.Stock
import Next.Questions.Samples.Clinic

/-! The sample specs, right and each with one mistake, and where the mistake has to show. -/

namespace Tazuna.Questions

open Tazuna.Core Tazuna.Meaning

structure Try where
  name : String
  spec : Spec
  /-- who, and which of its rules: written down before it was run, but for the three marked as wrong first -/
  foreseen : List (String × Target) := []
  /-- the rules broken as a service starts -/
  atStart : List (String × Target) := []

/-! ## What is changed -/

private def todo (s : Service ToDo.topics) : Spec :=
  { topics := ToDo.topics, services := [s], externals := [ToDo.mailer] }

private def addAt (hours : Int) : Command ToDo.Data ToDo.Event := { ToDo.add with
  events := .leaf (.ok [Term.inj 0 rfl (Term.args3 (ToDo.newId Term.v2) (Term.field 1 Term.v1)
    (Term.later (Term.field 0 Term.v2) (Term.hours hours)))]) }

private def addAny : Command ToDo.Data ToDo.Event := { ToDo.add with requires := [] }

private def completeLeaves : Term [ToDo.Data, ToDo.Event] ToDo.Data := .case Term.v1
  (.cons (ToDo.put Term.v3 Term.v0 (ToDo.task Term.v1 (ToDo.pending Term.v2)))
  (.cons Term.v1 (.cons (ToDo.put Term.v2 Term.v0 (ToDo.task Term.v1 ToDo.sent)) .nil)))

private def remindedLeaves : Term [ToDo.Data, ToDo.Event] ToDo.Data := .case Term.v1
  (.cons (ToDo.put Term.v3 Term.v0 (ToDo.task Term.v1 (ToDo.pending Term.v2)))
  (.cons (ToDo.dataOf (Term.op (.tableDelete .id ToDo.Task rfl) (Term.args2 (ToDo.tasksOf Term.v1) Term.v0)))
  (.cons Term.v2 .nil)))

private def someTask : Rule [ToDo.Data, .ownPast ToDo.topics ToDo.Event] :=
  ⟨"there_is_a_task", Term.lt (.int 0) (Term.op (.tableSize .id ToDo.Task rfl) (Term.args1 (ToDo.tasksOf Term.v0)))⟩

private def charge (orders : Service Charge.topics) (payments : Service Charge.topics)
    (card : External Charge.topics) : Spec :=
  { topics := Charge.topics, services := [orders, payments], externals := [card] }

private def asksTwice : Service Charge.topics := { Charge.Orders.service with
  data := Charge.Orders.Data
  event := Charge.Orders.Event
  outputs := [{ Charge.Orders.askCharge with
    messages := .case Term.v0 (.cons (Term.bagOf [Charge.charge Term.v0 Term.v1, Charge.charge Term.v0 Term.v1])
      (.cons (Term.bagOf []) (.cons (Term.bagOf []) .nil))) }] }

private def settledIsLost : Service Charge.topics := { Charge.Payments.service with
  data := Charge.Payments.Data
  event := Charge.Payments.Event
  apply := .case (Term.v1 : Term [Charge.Payments.Data, Charge.Payments.Event] Charge.Payments.Event)
    (.cons (Charge.Payments.set Term.v2 Term.v0 (Charge.Payments.waits Term.v1)) (.cons Term.v3 .nil)) }

private def hearsAgain : Service Charge.topics := { Charge.Payments.service with
  data := Charge.Payments.Data
  event := Charge.Payments.Event
  hears := [{ Charge.Payments.hearCharge with
    events := .leaf [Term.inj 0 rfl (Term.args2 (Charge.orderOf Term.v1) (Charge.amountOf Term.v1))] },
    Charge.Payments.hearCard] }

/-- It sends no more than one reply in five minutes, and owes each within five. -/
private def slowCard : External Charge.topics := { Charge.cardCompany with
  sends := [{ topic := Charge.cardReplies, promises := [
    ⟨"one_reply_in_five_minutes", fn3 fun _ now past => Term.not
      (anyIn (Term.history past Charge.cardReplies) fun x =>
        Term.not (after now (Term.later (Term.sentAt x) (Term.minutes 5))))⟩] }] }

/-- A device that owes a next renewal in time. -/
private def renews (promises : List (Rule [Lease.Renewal, .instant, .past Lease.topics])) : External Lease.topics :=
  { name := "devices", receives := []
    sends := [{ topic := Lease.renewals, promises := promises }]
    deadlines := [{
      name := "renewed_within_a_minute"
      after := Lease.renewals
      due := fn2 fun _ t => Term.some_ (Term.later t (Term.minutes 1))
      done := fn2 fun r past => anyIn (Term.history past Lease.renewals) fun x =>
        Term.and (Term.same (Lease.leaseOf (Term.message x)) (Lease.leaseOf r))
          (Term.lt (Lease.numberOf r) (Lease.numberOf (Term.message x))) }] }

private def goesUp : Rule [Lease.Renewal, .instant, .past Lease.topics] :=
  ⟨"numbers_go_up", fn3 fun r _ past => allIn (Term.history past Lease.renewals) fun x =>
    Term.or (Term.ne (Lease.leaseOf (Term.message x)) (Lease.leaseOf r))
      (Term.lt (Lease.numberOf (Term.message x)) (Lease.numberOf r))⟩

private def belowTen : Rule [Lease.Renewal, .instant, .past Lease.topics] :=
  ⟨"numbers_stay_below_ten", fn3 fun r _ _ => Term.lt (Lease.numberOf r) (.int 10)⟩

private def lease (devices : External Lease.topics) : Spec :=
  { topics := Lease.topics, services := [Lease.service {}], externals := [devices] }

/-! ## The specs -/

def toDos : List Try :=
  let inTime := ("todo", Target.deadline "an_added_task_is_reminded_or_done_in_time")
  let waits := ("todo", Target.always "an_added_task_waits_or_is_settled")
  let isOpen := ("todo", Target.ensures "add" "the_new_task_is_open")
  [ { name := "to_do", spec := ToDo.spec }
  , { name := "tasks, as it was written", spec := todo ((ToDo.service).without "an_added_task_waits_or_is_settled")
      foreseen := [inTime] }
  , { name := "to_do: the reminder is two hours ahead", foreseen := [waits, isOpen]
      spec := todo { ToDo.service with data := ToDo.Data, event := ToDo.Event, commands := [addAt 2, ToDo.complete] } }
  , { name := "to_do: the reminder was due an hour ago", foreseen := [waits, isOpen, ("todo", .rowTooLate "remind")]
      spec := todo { ToDo.service with data := ToDo.Data, event := ToDo.Event, commands := [addAt (-1), ToDo.complete] } }
  , { name := "to_do: complete leaves the row", foreseen := [("todo", .ensures "complete" "the_task_is_gone")]
      spec := todo { ToDo.service with data := ToDo.Data, event := ToDo.Event, apply := completeLeaves } }
  , { name := "to_do: a reminded task still waits", foreseen := [("todo", .timeStands)]
      spec := todo { ToDo.service with data := ToDo.Data, event := ToDo.Event, apply := remindedLeaves } }
  , { name := "to_do: an empty title is let in", foreseen := [("todo", .always "no_title_is_empty")]
      spec := todo { ToDo.service with data := ToDo.Data, event := ToDo.Event, commands := [addAny, ToDo.complete] } }
  , { name := "to_do: the deadline is a minute shorter", spec := todo (ToDo.service 0), foreseen := [inTime] }
  , { name := "to_do: there is always a task", foreseen := [("todo", .always "there_is_a_task")]
      atStart := [("todo", .always "there_is_a_task")]
      spec := todo { ToDo.service with data := ToDo.Data, event := ToDo.Event, always := someTask :: ToDo.service.always } }
  ]

def charges : List Try :=
  let inTime := ("payments", Target.deadline "each_charge_is_answered_in_time")
  let once := ("payments", Target.promise "card_orders" "one_card_order_for_an_order")
  let stands := ("payments", Target.always "each_order_stands_as_was_told")
  let heard := ("payments", Target.always "a_card_reply_heard_settled_its_order")
  let with_ := fun p => charge Charge.Orders.service p Charge.cardCompany
  [ { name := "charge", spec := Charge.spec }
  , { name := "charge: six minutes to answer", spec := with_ (Charge.Payments.service 6), foreseen := [inTime] }
  , { name := "charge: what is settled is not kept", spec := with_ settledIsLost, foreseen := [stands, heard] }
  , { name := "charge: a charge heard again is asked again", spec := with_ hearsAgain, foreseen := [once, stands, heard] }
  , { name := "charge: orders asks twice", spec := charge asksTwice Charge.Payments.service Charge.cardCompany
      foreseen := [("orders", .promise "charges" "one_charge_for_an_order")] }
  , { name := "charge: no rule says that a charge waits", foreseen := [inTime]
      spec := with_ (Charge.Payments.service.without "a_charge_heard_is_answered_or_waits_in_time") }
    -- Wrong first: a reply heard for an order that is not known settles nothing, which was not seen.
  , { name := "charge: no rule says that an order told of is known", foreseen := [once, stands, heard]
      spec := with_ (Charge.Payments.service.without "each_order_told_of_is_known") }
    -- Wrong first: with the promise of the card company replaced, it may also reply to what nobody asked.
  , { name := "charge: the card company replies once in five minutes"
      spec := charge Charge.Orders.service Charge.Payments.service slowCard
      foreseen := [heard, ("outside", .deadline "answers_in_five_minutes")] }
  ]

def libraries : List Try :=
  let inTime := ("lending", Target.deadline "overdue_within_a_day_unless_returned")
  let toldAsLent := ("lending", Target.always "a_book_that_is_out_was_told_as_lent")
  let isOut := ("lending", Target.always "a_loan_told_and_not_over_is_out")
  let less := fun rule => { Library.spec with
    services := [(Library.Lending.service {}).without rule, Library.Mail.service {}] }
  [ { name := "library", spec := Library.spec }
  , { name := "library: a returned book stays out", spec := Library.spec { returnedStays := true }
      foreseen := [toldAsLent] }
  , { name := "library: an overdue book is not marked", spec := Library.spec { overdueForgets := true }
      foreseen := [("lending", .timeStands), ("lending", .always "found_overdue_means_told")] }
  , { name := "library: overdue is said twice", spec := Library.spec { saysOverdueTwice := true }
      foreseen := [("lending", .promise "news" "once_for_each_loan")] }
  , { name := "library: a book that is out is lent", spec := Library.spec { lendsTwice := true }
      foreseen := [isOut, ("lending", .ensures "borrow" "the_book_is_out")] }
  , { name := "library: a loan is of sixteen days", spec := Library.spec { dueLater := true }, foreseen := [isOut] }
  , { name := "library: overdue within no time", spec := Library.spec { deadlineDays := 14 }, foreseen := [inTime] }
  , { name := "library: nothing is ever returned", spec := Library.spec { neverReturned := true }
      foreseen := [("lending", .promise "news" "nothing_is_returned")] }
  , { name := "library: no rule says that a loan is out", spec := less "a_loan_told_and_not_over_is_out"
      foreseen := [inTime] }
  , { name := "library: no rule says that a loan is of one book", spec := less "a_loan_is_of_one_book"
      foreseen := [toldAsLent] }
  , { name := "library: a letter for each time it is heard", spec := Library.spec {} { writesTwice := true }
      foreseen := [("mail", .promise "letters" "one_letter_for_a_loan")] }
  , { name := "library: letters are not remembered", spec := Library.spec {} { forgets := true }
      foreseen := [("mail", .always "a_loan_is_remembered_when_its_letter_left")] }
  , { name := "library: news is heard six minutes late", spec := Library.spec {} { hearsLate := true }
      foreseen := [("mail", .deadline "a_letter_within_five_minutes_of_overdue")] }
  , { name := "library: a letter for a book that came back", spec := Library.spec {} { writesOnReturn := true }
      foreseen := [("mail", .promise "letters" "only_for_an_overdue_book"), ("mail", .promise "letters" "one_letter_for_a_loan")] }
  ]

def signs : List Try :=
  let up := ("branches", Target.promise "signs" "numbers_go_up")
  [ { name := "sign", spec := Sign.spec }
  , { name := "sign, as it was written", spec := Sign.spec { countsAreTold := false }, foreseen := [up] }
  , { name := "sign: the number stays", spec := Sign.spec { numberStays := true }, foreseen := [up] }
  , { name := "sign: the number is not kept", spec := Sign.spec { notCounted := true }
      foreseen := [("branches", .always "no_number_told_is_above_the_count")] }
  ]

def leases : List Try :=
  let ended := ("leases", Target.promise "endings" "no_renewed_lease_ends")
  let waits := ("leases", Target.always "a_renewal_heard_is_over_or_ends_in_time")
  [ { name := "lease", spec := Lease.spec }
  , { name := "lease, as it was written", spec := Lease.spec { notAtFive := true }, foreseen := [ended] }
  , { name := "lease: it ends after four minutes", spec := Lease.spec { endsAfter := 4 }, foreseen := [waits] }
  , { name := "lease: six minutes to end", spec := Lease.spec { deadline := 6 }
      foreseen := [("leases", .deadline "a_silent_lease_ends_in_seven_minutes")] }
  , { name := "lease: an ended lease stays", spec := Lease.spec { keepsRow := true }, foreseen := [("leases", .timeStands)] }
  , { name := "lease: an old renewal counts", spec := Lease.spec { takesOld := true }
      foreseen := [("leases", .always "what_was_heard_is_known"), waits] }
  , { name := "lease: no rule says that what was heard is known", foreseen := [waits]
      spec := { Lease.spec with services := [(Lease.service {}).without "what_was_heard_is_known"] } }
    -- Wrong first: no message was found, since no pick made a renewal with the next number.
  , { name := "lease: devices owe the next renewal", spec := lease (renews [goesUp]) }
  , { name := "lease: devices owe the next renewal and run out of numbers", spec := lease (renews [goesUp, belowTen])
      foreseen := [("outside", .deadline "renewed_within_a_minute")] }
  ]

def stocks : List Try :=
  let less := ("stock", Target.always "never_less_than_nothing")
  [ { name := "stock", spec := Stock.spec }
  , { name := "stock: each line is looked at alone", spec := Stock.spec { looksAtOneLine := true }, foreseen := [less] }
  , { name := "stock: a delivery of any amount", spec := Stock.spec { anyAmount := true }, foreseen := [less] }
  , { name := "stock: an order takes nothing, which no rule forbids", spec := Stock.spec { takesNothing := true } }
  , { name := "stock: an order reserves one item", spec := Stock.spec { promisesOneItem := true }
      foreseen := [("stock", .promise "reservations" "an_order_reserves_one_item")] }
  ]

def clinics : List Try :=
  let after := ("appointments", Target.promise "news" "ended_only_after_booked")
  let once := ("appointments", Target.promise "news" "ends_at_most_once")
  let settled := ("appointments", Target.deadline "settled_within_a_day_after_its_time")
  let texted := ("reminders", Target.deadline "a_missed_patient_is_texted_or_skipped_in_time")
  [ { name := "clinic", spec := Clinic.spec }
  , { name := "clinic, as it was written"
      spec := Clinic.spec { standsAsTold := false, bookingsAreKnown := false, countsAreTold := false }
        { heardIsSettled := false, seenIsSettled := false }
      foreseen := [after, once, ("appointments", .promise "signs" "numbers_go_up"), settled, texted] }
  , { name := "clinic: a time in the past is booked", spec := Clinic.spec { booksThePast := true }
      foreseen := [("appointments", .rowTooLate "time_went_by")] }
  , { name := "clinic: anything is cancelled", spec := Clinic.spec { cancelsAny := true }, foreseen := [after, once] }
  , { name := "clinic: patients are compared, not doctors", spec := Clinic.spec { looksAtPatient := true }
      foreseen := [("appointments", .always "one_patient_at_a_time")] }
  , { name := "clinic: missed after a day", spec := Clinic.spec { missedLate := 24 }, foreseen := [settled] }
  , { name := "clinic: silence of the insurer changes nothing", spec := Clinic.spec { forgetsToPay := true }
      foreseen := [("appointments", .timeStands)] }
  , { name := "clinic: no rule says that a booking is known", spec := Clinic.spec { bookingsAreKnown := false }
      foreseen := [settled] }
  , { name := "clinic: four minutes to text", spec := Clinic.spec {} { minutes := 4 }, foreseen := [texted] }
  , { name := "clinic: who was texted is forgotten", spec := Clinic.spec {} { forgets := true }
      foreseen := [("reminders", .always "an_appointment_with_a_text_was_seen")] }
  , { name := "clinic: no rule says that one seen is settled", spec := Clinic.spec {} { seenIsSettled := false }
      foreseen := [("reminders", .always "a_missed_one_heard_is_settled")] }
  ]

def tries : List Try := toDos ++ charges ++ libraries ++ signs ++ leases ++ stocks ++ clinics

-- The one that breaks a rule as it starts is refused by its form already.
#guard tries.all fun t => (unfit t.spec).length == t.atStart.length

end Tazuna.Questions

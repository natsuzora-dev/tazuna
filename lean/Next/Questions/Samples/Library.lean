import Next.Questions.Samples.Write

/-! Members borrow books for 14 days. A book that is still out then is overdue, and a letter is written
to the member. -/

namespace Tazuna.Questions.Library

open Tazuna.Core Tazuna.Meaning

@[reducible] def Loan3 : Fields := .cons (some "loan") .id (.cons (some "book") .id (.cons (some "member") .id .nil))
@[reducible] def News : Ty := .data "News"
  (.cons "BookLent" Loan3 (.cons "BookReturned" (.cons (some "loan") .id .nil) (.cons "BookOverdue" Loan3 .nil)))
@[reducible] def Letter : Ty := .record "Letter" Loan3
@[reducible] def topics : Topics := [⟨"news", News⟩, ⟨"letters", Letter⟩]
@[reducible] def news : topics.One := ⟨0, by decide⟩
@[reducible] def letters : topics.One := ⟨1, by decide⟩

variable {ctx : List Ty}

def lent (loan book member : Term ctx .id) : Term ctx News := Term.inj 0 rfl (Term.args3 loan book member)
def returned (loan : Term ctx .id) : Term ctx News := Term.inj 1 rfl (Term.args1 loan)
def overdue (loan book member : Term ctx .id) : Term ctx News := Term.inj 2 rfl (Term.args3 loan book member)
def loanOf (n : Term ctx News) : Term ctx .id :=
  .case n (on3 (fun l _ _ => l) (on1 (fun l => l) (on3 (fun l _ _ => l) .nil)))
def isLent (n : Term ctx News) : Term ctx .bool := .case n (.cons yes (rest no))
def isOver (past : Term ctx (.past topics)) (loan : Term ctx .id) : Term ctx .bool :=
  said past news fun m => Term.and (Term.not (isLent m)) (Term.same (loanOf m) loan.wk)

/-! ## Lending -/

namespace Lending

@[reducible] def Due : Ty := .data "Due" (.cons "DueAt" (.cons none .instant .nil) (.cons "FoundOverdue" .nil .nil))
@[reducible] def Loan : Ty := .record "Loan" (.cons (some "id") .id (.cons (some "member") .id
  (.cons (some "note") .str (.cons (some "due") Due .nil))))
@[reducible] def Data : Ty := .record "Data" (.cons (some "loans") (.table .id Loan) .nil)
@[reducible] def Event : Ty := .data "Event"
  (.cons "Lent" (.cons (some "loan") .id (.cons (some "book") .id (.cons (some "member") .id
    (.cons (some "due") .instant .nil))))
  (.cons "Returned" (.cons (some "loan") .id (.cons (some "book") .id .nil))
  (.cons "NoteWritten" (.cons (some "book") .id (.cons (some "note") .str .nil))
  (.cons "BecameOverdue" Loan3 .nil))))
@[reducible] def Caller : Ty := .data "Caller" (.cons "Member" .nil (.cons "Staff" .nil .nil))
@[reducible] def Refusal : Ty := .data "Refusal" (.cons "AlreadyOut" .nil (.cons "NotOut" .nil .nil))
@[reducible] def Borrow : Ty := .record "Borrow" (.cons (some "book") .id (.cons (some "member") .id .nil))
@[reducible] def Note : Ty := .record "Note" (.cons (some "book") .id (.cons (some "text") .str .nil))
@[reducible] def Own : Ty := .ownPast topics Event

def loans (d : Term ctx Data) : Term ctx (.table .id Loan) := Term.field 0 d
def data (x : Term ctx (.table .id Loan)) : Term ctx Data := Term.rcd (Term.args1 x)
def mkLoan (id member : Term ctx .id) (note : Term ctx .str) (due : Term ctx Due) : Term ctx Loan :=
  Term.rcd (.cons id (Term.args3 member note due))
def idOf (l : Term ctx Loan) : Term ctx .id := Term.field 0 l
def memberOf (l : Term ctx Loan) : Term ctx .id := Term.field 1 l
def noteOf (l : Term ctx Loan) : Term ctx .str := Term.field 2 l
def dueOf (l : Term ctx Loan) : Term ctx Due := Term.field 3 l
def dueAt (t : Term ctx .instant) : Term ctx Due := Term.inj 0 rfl (Term.args1 t)
def found : Term ctx Due := Term.inj 1 rfl .nil

def changeLoan (d : Term ctx Data) (book : Term ctx .id) (f : V (Loan :: ctx) Loan → Term (Loan :: ctx) Loan) :
    Term ctx Data :=
  .case (rowOf (loans d) book) (.cons (data (rowPut (loans d.wk) book.wk (f (bound .here)))) (.cons d.wk .nil))

/-- What is not as it should be. -/
structure Mistakes where
  returnedStays : Bool := false
  overdueForgets : Bool := false
  saysOverdueTwice : Bool := false
  lendsTwice : Bool := false
  dueLater : Bool := false
  deadlineDays : Int := 15
  neverReturned : Bool := false

variable (m : Mistakes)

def apply : Term [Data, Event] Data := fn2 fun d e => .case e
  (on4 (fun loan book member due => data (rowPut (loans d) book (mkLoan loan member (.str str!"") (dueAt due))))
  (on2 (fun _ book => if m.returnedStays then d else data (rowGone (loans d) book))
  (on2 (fun book note => changeLoan d book fun l => mkLoan (idOf l) (memberOf l) note (dueOf l))
  (on3 (fun _ book _ => if m.overdueForgets then d else
      changeLoan d book fun l => mkLoan (idOf l) (memberOf l) (noteOf l) found) .nil))))

def isMember {a : Ty} : Term [.ask Caller a] .bool := fn1 fun x => Term.same (who x) (Term.inj 0 rfl .nil)
def isStaff {a : Ty} : Term [.ask Caller a] .bool := fn1 fun x => Term.same (who x) (Term.inj 1 rfl .nil)
def anybody {a : Ty} : Term [.ask Caller a] .bool := Term.or isMember isStaff

def borrow : Command Data Event where
  name := "borrow"
  caller := Caller
  payload := Borrow
  refusal := Refusal
  allows := isMember
  requires := []
  events := tree fun d ask step =>
    let lend {c : List Ty} [In [Data, .ask Caller Borrow, .step] c] : Tree (Answer Refusal Event) c :=
      .leaf (.ok [Term.inj 0 rfl (.cons (newId str!"loan" step) (Term.args3 (Term.field 0 (what ask))
        (Term.field 1 (what ask)) (Term.later (Term.field 0 step) (days (if m.dueLater then 16 else 14)))))])
    .case (rowOf (loans d) (Term.field 0 (what ask)))
      (arm1 (fun _ => if m.lendsTwice then lend else .leaf (.error (Term.inj 0 rfl .nil))) (arm1 (fun _ => lend) .nil))
  ensures := [⟨"the_book_is_out", fn3 fun ch ask _ => Term.and
    (Term.same (rowsSize (loans (Term.field 1 ch))) (Term.add (rowsSize (loans (Term.field 0 ch))) (.int 1)))
    (Term.ne (rowOf (loans (Term.field 1 ch)) (Term.field 0 (what ask))) noError)⟩]

def notOut : Term ctx Refusal := Term.inj 1 rfl .nil

def giveBack : Command Data Event where
  name := "give_back"
  caller := Caller
  payload := .id
  refusal := Refusal
  allows := anybody
  requires := []
  events := tree fun d ask _ => .case (rowOf (loans d) (what ask))
    (arm1 (fun l => .leaf (.ok [Term.inj 1 rfl (Term.args2 (idOf l) (what ask))]))
    (arm1 (fun _ => .leaf (.error notOut)) .nil))
  ensures := []

def writeNote : Command Data Event where
  name := "write_note"
  caller := Caller
  payload := Note
  refusal := Refusal
  allows := isStaff
  requires := [⟨"the_note_says_something", fn1 fun n => Term.ne (Term.field 1 n) (.str str!"")⟩]
  events := tree fun d ask _ => .case (rowOf (loans d) (Term.field 0 (what ask)))
    (arm1 (fun _ => .leaf (.ok [Term.inj 2 rfl (Term.args2 (Term.field 0 (what ask)) (Term.field 1 (what ask)))]))
    (arm1 (fun _ => .leaf (.error notOut)) .nil))
  ensures := []

def bookIsDue : Timer Data Event where
  name := "book_is_due"
  key := .id
  value := Loan
  rows := fn1 fun d => loans d
  due := fn1 fun l => .case (dueOf l) (on1 (fun t => Term.some_ t) (on0 Term.none_ .nil))
  lateBy := .atMost 3600000
  events := tree fun _ row _ => .leaf
    [Term.inj 3 rfl (Term.args3 (idOf (Term.field 1 row)) (Term.field 0 row) (memberOf (Term.field 1 row)))]

def sendNews : Output topics Event where
  topic := news
  promises := [
    ⟨"returned_only_after_lent", fn3 fun x _ past => .case x
      (.cons yes (on1 (fun loan => said past news fun y => Term.and (isLent y) (Term.same (loanOf y) loan))
        (.cons yes .nil)))⟩,
    ⟨"once_for_each_loan", fn3 fun x _ past => Term.not (wasSaid past news x)⟩] ++
    if m.neverReturned then [⟨"nothing_is_returned", fn3 fun x _ _ => .case x (.cons yes (.cons no (.cons yes .nil)))⟩]
    else []
  messages := fn1 fun e => .case e
    (on4 (fun loan book member _ => Term.bagOf [lent loan book member])
    (on2 (fun loan _ => Term.bagOf [returned loan])
    (.cons (Term.bagOf [])
    (on3 (fun loan book member => Term.bagOf
      ([overdue loan book member] ++ if m.saysOverdueTwice then [overdue loan book member] else [])) .nil))))

def service : Service topics where
  name := "lending"
  start := data rows0
  apply := apply m
  commands := [borrow m, giveBack, writeNote]
  timers := [bookIsDue]
  outputs := [sendNews m]
  always := [
    ⟨"a_book_that_is_out_was_told_as_lent", fn2 fun d own => rowsAll (loans d) fun book l => Term.and
      (wasSaid (sentOf own) news (lent (idOf l) book (memberOf l)))
      (Term.not (wasSaid (sentOf own) news (returned (idOf l))))⟩,
    ⟨"found_overdue_means_told", fn2 fun d own => rowsAll (loans d) fun book l => Term.same
      (wasSaid (sentOf own) news (overdue (idOf l) book (memberOf l))) (Term.same (dueOf l) found)⟩,
    ⟨"a_loan_told_and_not_over_is_out", fn2 fun d own => allIn (Term.history (sentOf own) news) fun told =>
      .case (Term.message told)
        (on3 (fun loan book _ => Term.or (isOver (sentOf own) loan)
          (.case (rowOf (loans d) book)
            (on1 (fun l => .case (dueOf l)
              (on1 (fun t => Term.and (Term.same (idOf l) loan)
                (Term.not (after t (Term.later (Term.sentAt told) (days 14)))))
              (on0 no .nil)))
            (.cons no .nil))))
        (.cons yes (.cons yes .nil)))⟩,
    ⟨"a_loan_is_of_one_book", fn2 fun d _ => rowsAll (loans d) fun _ one =>
      Term.same (rowsCount (loans d) fun _ other => Term.same (idOf other) (idOf one)) (.int 1)⟩]
  deadlines := [{
    name := "overdue_within_a_day_unless_returned"
    after := news
    due := fn2 fun x t => .case x
      (on3 (fun _ _ _ => Term.some_ (Term.later t (days m.deadlineDays))) (.cons Term.none_ (.cons Term.none_ .nil)))
    done := fn2 fun x past => isOver past (loanOf x) }]

end Lending

/-! ## Mail -/

namespace Mail

@[reducible] def Data : Ty := .record "Data" (.cons (some "written") (.table .id .nil) .nil)
@[reducible] def Event : Ty := .data "Event" (.cons "LetterNeeded" Loan3 .nil)

def written (d : Term ctx Data) : Term ctx (.table .id .nil) := Term.field 0 d
def hasLetter (past : Term ctx (.past topics)) (loan : Term ctx .id) : Term ctx .bool :=
  said past letters fun l => Term.same (Term.field 0 l) loan.wk
def letter (loan book member : Term ctx .id) : Term ctx Letter := Term.rcd (Term.args3 loan book member)

structure Mistakes where
  writesTwice : Bool := false
  forgets : Bool := false
  hearsLate : Bool := false
  writesOnReturn : Bool := false

variable (m : Mistakes)

def hearNews : Hear topics Data Event where
  name := "hear_news"
  topic := news
  lateBy := .atMost (if m.hearsLate then 360000 else 300000)
  events := tree fun d (x : V _ News) _ => .case x
    (arm3 (fun _ _ _ => .leaf [])
    (arm1 (fun loan => .leaf (if m.writesOnReturn then [Term.inj 0 rfl (Term.args3 loan loan loan)] else []))
    (arm3 (fun loan book member => .case (rowOf (written d) loan)
      (arm1 (fun _ => .leaf (if m.writesTwice then [Term.inj 0 rfl (Term.args3 loan book member)] else []))
      (arm1 (fun _ => .leaf [Term.inj 0 rfl (Term.args3 loan book member)]) .nil))) .nil)))

def service : Service topics where
  name := "mail"
  start := Term.rcd (Term.args1 rows0)
  apply := fn2 fun d e => if m.forgets then d else
    .case e (on3 (fun loan _ _ => Term.rcd (Term.args1 (rowPut (written d) loan Term.nilV))) .nil)
  hears := [hearNews m]
  outputs := [{
    topic := letters
    promises := [
      ⟨"only_for_an_overdue_book", fn3 fun l _ past => wasSaid past news
        (overdue (Term.field 0 l) (Term.field 1 l) (Term.field 2 l))⟩,
      ⟨"one_letter_for_a_loan", fn3 fun l _ past => Term.not (wasSaid past letters l)⟩]
    messages := fn1 fun e => .case e (on3 (fun loan book member => Term.bagOf [letter loan book member]) .nil) }]
  always := [
    ⟨"overdue_heard_means_a_letter", fn2 fun _ own => allIn (Term.history (heardOf own) news) fun h =>
      .case (Term.message h) (.cons yes (.cons yes (on3 (fun loan _ _ => hasLetter (sentOf own) loan) .nil)))⟩,
    ⟨"a_loan_is_remembered_when_its_letter_left", fn2 fun d own => Term.and
      (rowsAll (written d) fun loan _ => hasLetter (sentOf own) loan)
      (allIn (Term.history (sentOf own) letters) fun l =>
        Term.same (rowOf (written d) (Term.field 0 (Term.message l))) (Term.ok_ Term.nilV))⟩]
  deadlines := [{
    name := "a_letter_within_five_minutes_of_overdue"
    after := news
    due := fn2 fun x t => .case x
      (.cons Term.none_ (.cons Term.none_ (on3 (fun _ _ _ => Term.some_ (Term.later t (Term.minutes 5))) .nil)))
    done := fn2 fun x past => hasLetter past (loanOf x) }]

end Mail

def spec (l : Lending.Mistakes := {}) (m : Mail.Mistakes := {}) : Spec where
  topics := topics
  services := [Lending.service l, Mail.service m]
  externals := [{ name := "post", sends := [], deadlines := [], receives := [letters] }]

#guard (unfit (spec {} {})).isEmpty

end Tazuna.Questions.Library

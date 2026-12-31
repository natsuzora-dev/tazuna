import Next.Meaning.Run
import Next.Meaning.Fit

/-! The to-do list of the language's own examples: users add tasks and complete them, and an hour after
a task was added, if it is still open, a reminder is mailed. -/

namespace Tazuna.Meaning.ToDo

open Tazuna.Core

/-! ## Types -/

@[reducible] def Reminder : Ty :=
  .data "Reminder" (.cons "Pending" (.cons (some "at") .instant .nil) (.cons "Sent" .nil .nil))

@[reducible] def Task : Ty :=
  .record "Task" (.cons (some "title") .str (.cons (some "reminder") Reminder .nil))

@[reducible] def Tasks : Ty := .table .id Task

@[reducible] def Data : Ty := .record "Data" (.cons (some "tasks") Tasks .nil)

@[reducible] def Event : Ty :=
  .data "Event"
    (.cons "Added" (.cons (some "task") .id (.cons (some "title") .str (.cons (some "remind_at") .instant .nil)))
    (.cons "Completed" (.cons (some "task") .id .nil)
    (.cons "Reminded" (.cons (some "task") .id (.cons (some "title") .str .nil)) .nil)))

@[reducible] def User : Ty := .data "User" (.cons "User" .nil .nil)
@[reducible] def Refusal : Ty := .data "Refusal" (.cons "NoSuchTask" .nil .nil)
@[reducible] def Mail : Ty := .record "Mail" (.cons (some "subject") .str .nil)

@[reducible] def topics : Topics := [⟨"mails", Mail⟩]
@[reducible] def mails : topics.One := ⟨0, by decide⟩

variable {ctx : List Ty}

def tasksOf (d : Term ctx Data) : Term ctx Tasks := Term.field 0 d
def dataOf (t : Term ctx Tasks) : Term ctx Data := Term.rcd (Term.args1 t)
def task (title : Term ctx .str) (reminder : Term ctx Reminder) : Term ctx Task :=
  Term.rcd (Term.args2 title reminder)
def titleOf (t : Term ctx Task) : Term ctx .str := Term.field 0 t
def reminderOf (t : Term ctx Task) : Term ctx Reminder := Term.field 1 t
def pending (at_ : Term ctx .instant) : Term ctx Reminder := Term.inj 0 rfl (Term.args1 at_)
def sent : Term ctx Reminder := Term.inj 1 rfl .nil
def get (d : Term ctx Data) (key : Term ctx .id) : Term ctx (.res Task .nil) :=
  Term.op (.tableGet .id Task rfl) (Term.args2 (tasksOf d) key)
def put (d : Term ctx Data) (key : Term ctx .id) (t : Term ctx Task) : Term ctx Data :=
  dataOf (Term.op (.tableInsert .id Task rfl) (Term.args3 (tasksOf d) key t))
def newId (step : Term ctx .step) : Term ctx .id :=
  Term.op (.newId str!"task") (Term.args1 (Term.field 1 step))

/-! ## The service -/

def apply : Term [Data, Event] Data :=
  .case Term.v1
    (.cons (put Term.v3 Term.v0 (task Term.v1 (pending Term.v2)))
    (.cons (dataOf (Term.op (.tableDelete .id Task rfl) (Term.args2 (tasksOf Term.v1) Term.v0)))
    (.cons (put Term.v2 Term.v0 (task Term.v1 sent)) .nil)))

/-- `is_settled(past, task)`. -/
def isSettled (past : Term ctx (.ownPast topics Event)) (key : Term ctx .id) : Term ctx .bool :=
  Term.anyOf (Term.field 2 past)
    (.case (Term.message (m := Event) Term.v0)
      (.cons (.bool false)
      (.cons (Term.same Term.v0 key.wk2)
      (.cons (Term.same Term.v0 key.wk3) .nil))))

def isUser {a : Ty} : Term [.ask User a] .bool := Term.same (Term.field 0 Term.v0) (Term.inj 0 rfl .nil)

def inAnHour (step : Term ctx .step) : Term ctx .instant := Term.later (Term.field 0 step) (Term.hours 1)

def add : Command Data Event where
  name := "add"
  caller := User
  payload := .str
  refusal := Refusal
  allows := isUser
  requires := [⟨"title_is_not_empty", Term.ne Term.v0 (.str str!"")⟩]
  events := .leaf (.ok [Term.inj 0 rfl (Term.args3 (newId Term.v2) (Term.field 1 Term.v1) (inAnHour Term.v2))])
  ensures := [⟨"the_new_task_is_open", Term.same (get (Term.field 1 Term.v0) (newId Term.v2))
    (Term.ok_ (task (Term.field 1 Term.v1) (pending (inAnHour Term.v2))))⟩]

def complete : Command Data Event where
  name := "complete"
  caller := User
  payload := .id
  refusal := Refusal
  allows := isUser
  requires := []
  events := .case (get Term.v0 (Term.field 1 Term.v1))
    (.cons (.leaf (.ok [Term.inj 1 rfl (Term.args1 (Term.field 1 Term.v2))]))
    (.cons (.leaf (.error (Term.inj 0 rfl .nil))) .nil))
  ensures := [⟨"the_task_is_gone", Term.same (get (Term.field 1 Term.v0) (Term.field 1 Term.v1))
    (Term.err_ Term.nilV)⟩]

def openTasks : Query Data where
  name := "open_tasks"
  caller := User
  payload := .nil
  answer := .int
  allows := isUser
  requires := []
  result := Term.op (.tableSize .id Task rfl) (Term.args1 (tasksOf Term.v0))

def remind : Timer Data Event where
  name := "remind"
  key := .id
  value := Task
  rows := tasksOf Term.v0
  due := .case (reminderOf Term.v0) (.cons (Term.some_ Term.v0) (.cons Term.none_ .nil))
  lateBy := .atMost 60000
  events := .leaf [Term.inj 2 rfl (Term.args2 (Term.field 0 Term.v1) (titleOf (Term.field 1 Term.v1)))]

def sendMails : Output topics Event where
  topic := mails
  promises := []
  messages := .case Term.v0
    (.cons (Term.bagOf []) (.cons (Term.bagOf [])
      (.cons (Term.bagOf [Term.rcd (Term.args1 Term.v1)]) .nil)))

def noTitleIsEmpty : Rule [Data, .ownPast topics Event] :=
  ⟨"no_title_is_empty", Term.op1 (.tableAll .id Task rfl) (Term.args1 (tasksOf Term.v0))
    (Term.ne (titleOf Term.v1) (.str str!""))⟩

def addedWaitsOrIsSettled : Rule [Data, .ownPast topics Event] :=
  ⟨"an_added_task_waits_or_is_settled",
    Term.allOf (Term.field 2 Term.v1) (.case (Term.message (m := Event) Term.v0)
      (.cons (Term.or (isSettled (.var (.there (.there (.there (.there (.there .here)))))) Term.v0)
          (Term.same (get Term.v4 Term.v0)
            (Term.ok_ (task Term.v1 (pending (Term.later (Term.sentAt Term.v3) (Term.hours 1)))))))
      (.cons (.bool true) (.cons (.bool true) .nil))))⟩

/-- An added task is reminded or done an hour and this many minutes after. -/
def settledInTime (minutes : Int) : OwnDeadline topics Event where
  name := "an_added_task_is_reminded_or_done_in_time"
  after := none
  due := .case Term.v0 (.cons (Term.some_ (Term.later Term.v4 (Term.minutes (60 + minutes))))
    (.cons Term.none_ (.cons Term.none_ .nil)))
  done := isSettled Term.v1 (.case Term.v0 (.cons Term.v0 (.cons Term.v0 (.cons Term.v0 .nil))))

/-- The service. Its timer may be a minute late, so with a deadline shorter than that a task can be
reminded too late. -/
def service (minutes : Int := 1) : Service topics where
  name := "todo"
  start := dataOf (Term.op (.tableNew .id Task rfl) .nil)
  apply := apply
  commands := [add, complete]
  queries := [openTasks]
  timers := [remind]
  outputs := [sendMails]
  always := [noTitleIsEmpty, addedWaitsOrIsSettled]
  ownDeadlines := [settledInTime minutes]

def mailer : External topics := { name := "mailer", sends := [], deadlines := [], receives := [mails] }

def spec : Spec := { topics := topics, services := [service], externals := [mailer] }

#guard (unfit spec).isEmpty

/-! ## Runs -/

private def user : Val := .con 0 []
private def asks (v : Val) : Val := .con 0 [user, v]
private def id (step : Int) : Val := .id (.made step str!"task")

/-- The turns of a run of `service minutes`, which starts at time 1000. -/
private def play (minutes : Int) (turns : List (Turn (service minutes) [mailer.toParty])) :
    Option (After topics) := runFrom (service minutes) _ 1000 turns

private def adds {m : Int} (title : Gleam.Str) : Turn (service m) [mailer.toParty] :=
  .own (.command ⟨0, by simp [service]⟩ (asks (.s title)))
private def completes {m : Int} (key : Val) : Turn (service m) [mailer.toParty] :=
  .own (.command ⟨1, by simp [service]⟩ (asks key))
private def reminds {m : Int} (key : Val) : Turn (service m) [mailer.toParty] :=
  .own (.fire ⟨0, by simp [service]⟩ key)

private def hour : Nat := 3600000
private def minute : Nat := 60000

/-- The run can happen, and this is what the service breaks in it. -/
private def breaks (r : Option (After topics)) (targets : List Target) : Bool := r.any (·.mine == targets)

private def rows (r : Option (After topics)) : Nat :=
  r.elim 0 fun a => (run (tasksOf (ctx := [Data]) Term.v0) (a.view.data, ())).rows.length

private def inTime : Target := .deadline "an_added_task_is_reminded_or_done_in_time"

-- A task is added; an hour later it is due, and its timer may wait a minute more, but the clock may not.
#guard breaks (play 1 [adds str!"milk", .wait hour, reminds (id 0), .wait hour]) []
#guard breaks (play 1 [adds str!"milk", .wait (hour + minute), reminds (id 0), .wait 1]) []
#guard (play 1 [adds str!"milk", .wait (hour + minute + 1)]).isNone
#guard (play 1 [adds str!"milk", .wait (hour - 1), reminds (id 0)]).isNone

-- The reminder leaves as a mail and as an own event, both at the time of the firing.
#guard (play 1 [adds str!"milk", .wait hour, reminds (id 0)]).any fun a =>
  a.view.sent.map (fun e => (e.time, e.step)) == [(3601000, 1)] && a.view.events.length == 2

-- With a deadline that leaves the timer no lateness, a reminder in the last minute is late. The deadline is
-- judged as the clock leaves its instant: met in it is in time.
#guard breaks (play 0 [adds str!"milk", .wait hour, reminds (id 0), .wait 1]) []
#guard breaks (play 0 [adds str!"milk", .wait hour, .wait 1, reminds (id 0)]) [inTime]
-- In one move of the clock the same: it is missed on the way.
#guard breaks (play 0 [adds str!"milk", .wait (hour + 1), reminds (id 0)]) [inTime]
#guard breaks (play 0 [adds str!"milk", completes (id 0), .wait (2 * hour)]) []

-- A task that is not there is refused, which is a step without events; an empty title is turned away.
#guard (play 1 [completes (id 0)]).isNone
#guard (play 1 [adds str!"milk", completes (id 0), completes (id 0)]).any fun a =>
  a.view.step == 3 && a.view.events.length == 2 && a.mine.isEmpty
#guard (play 1 [adds str!""]).isNone
#guard rows (play 1 [adds str!"milk", adds str!"milk", completes (id 1)]) == 1

end Tazuna.Meaning.ToDo

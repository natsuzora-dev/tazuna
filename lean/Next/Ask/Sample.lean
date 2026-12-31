import Next.Core

/-! A small service written out as terms, to check the meaning by examples and to measure what a
question about it costs: a to-do list with a reminder timer.

It is the same service the grammar's own example writes in the language; here it stands as the terms
a reader of a spec would get, with nothing of parsing or checking in the way. -/

namespace Tazuna.Sample

open Tazuna.Core

/-! ## The types -/

@[reducible] def Idt : Ty := .id

/-- `Pending(at)` or `Sent`. -/
@[reducible] def Reminder : Ty :=
  .data "Reminder" (.cons "Pending" (.cons (some "at") .instant .nil) (.cons "Sent" .nil .nil))

/-- `Task(title, reminder)`. -/
@[reducible] def Task : Ty :=
  .data "Task" (.cons "Task"
    (.cons (some "title") .str (.cons (some "reminder") Reminder .nil)) .nil)

/-- `Data(tasks)`, the state. -/
@[reducible] def Data : Ty :=
  .data "Data" (.cons "Data" (.cons (some "tasks") (.table Idt Task) .nil) .nil)

/-- `Added(task, title, remind_at)`, `Completed(task)`, `Reminded(task, title)`. -/
@[reducible] def Ev : Ty :=
  .data "Event"
    (.cons "Added"
      (.cons (some "task") Idt (.cons (some "title") .str (.cons (some "remind_at") .instant .nil)))
    (.cons "Completed" (.cons (some "task") Idt .nil)
    (.cons "Reminded" (.cons (some "task") Idt (.cons (some "title") .str .nil)) .nil)))

/-- One event of the past, with when it happened. -/
@[reducible] def Timed : Ty :=
  .data "Timed" (.cons "Timed" (.cons (some "at") .instant (.cons (some "event") Ev .nil)) .nil)

@[reducible] def Past : Ty := .bag Timed

@[reducible] def Mail : Ty := .data "Mail" (.cons "Mail" (.cons (some "text") .str .nil) .nil)

@[reducible] def User : Ty := .data "User" (.cons "Owner" .nil .nil)

/-- What a caller sends: who they are and what they ask. -/
@[reducible] def Ask (a : Ty) : Ty :=
  .data "Ask" (.cons "Ask" (.cons (some "caller") User (.cons (some "body") a .nil)) .nil)

/-- The step a handler runs in: when it is, and what it makes new ids from. -/
@[reducible] def Step : Ty :=
  .data "Step" (.cons "Step" (.cons (some "now") .instant (.cons (some "fresh") .fresh .nil)) .nil)

@[reducible] def ApplyArgs : Ty :=
  .data "ApplyArgs"
    (.cons "ApplyArgs" (.cons (some "data") Data (.cons (some "event") Ev .nil)) .nil)

@[reducible] def AddArgs : Ty :=
  .data "AddArgs" (.cons "AddArgs"
    (.cons (some "data") Data (.cons (some "ask") (Ask .str) (.cons (some "step") Step .nil))) .nil)

@[reducible] def DoneArgs : Ty :=
  .data "DoneArgs" (.cons "DoneArgs"
    (.cons (some "data") Data (.cons (some "ask") (Ask Idt) (.cons (some "step") Step .nil))) .nil)

@[reducible] def AlwaysArgs : Ty :=
  .data "AlwaysArgs"
    (.cons "AlwaysArgs" (.cons (some "data") Data (.cons (some "past") Past .nil)) .nil)

@[reducible] def RowArgs : Ty :=
  .data "RowArgs"
    (.cons "RowArgs" (.cons (some "key") Idt (.cons (some "row") Task .nil)) .nil)

/-- `time_to_remind`: one hour. -/
def toRemind : Int := 3600000
/-- `lateness`: the job that mails runs once a minute. -/
def lateness : Int := 60000

theorem idSimple : Idt.simple = true := by simp [Ty.simple]

/-! ## Reading a field, by its label -/

@[inline] def tasksOf {ctx} (d : Term ctx Data) : Term ctx (.table Idt Task) := Term.field 0 d
@[inline] def titleOf {ctx} (t : Term ctx Task) : Term ctx .str := Term.field 0 t
@[inline] def remOf {ctx} (t : Term ctx Task) : Term ctx Reminder := Term.field 1 t
@[inline] def atOf {ctx} (x : Term ctx Timed) : Term ctx .instant := Term.field 0 x
@[inline] def eventOf {ctx} (x : Term ctx Timed) : Term ctx Ev := Term.field 1 x
@[inline] def callerOf {ctx a} (x : Term ctx (Ask a)) : Term ctx User := Term.field 0 x
@[inline] def bodyOf {ctx a} (x : Term ctx (Ask a)) : Term ctx a := Term.field 1 x
@[inline] def nowOf {ctx} (x : Term ctx Step) : Term ctx .instant := Term.field 0 x
@[inline] def freshOf {ctx} (x : Term ctx Step) : Term ctx .fresh := Term.field 1 x
@[inline] def apData {ctx} (x : Term ctx ApplyArgs) : Term ctx Data := Term.field 0 x
@[inline] def apEvent {ctx} (x : Term ctx ApplyArgs) : Term ctx Ev := Term.field 1 x
@[inline] def adData {ctx} (x : Term ctx AddArgs) : Term ctx Data := Term.field 0 x
@[inline] def adAsk {ctx} (x : Term ctx AddArgs) : Term ctx (Ask .str) := Term.field 1 x
@[inline] def adStep {ctx} (x : Term ctx AddArgs) : Term ctx Step := Term.field 2 x
@[inline] def dnData {ctx} (x : Term ctx DoneArgs) : Term ctx Data := Term.field 0 x
@[inline] def dnAsk {ctx} (x : Term ctx DoneArgs) : Term ctx (Ask Idt) := Term.field 1 x
@[inline] def dnStep {ctx} (x : Term ctx DoneArgs) : Term ctx Step := Term.field 2 x
@[inline] def alData {ctx} (x : Term ctx AlwaysArgs) : Term ctx Data := Term.field 0 x
@[inline] def alPast {ctx} (x : Term ctx AlwaysArgs) : Term ctx Past := Term.field 1 x
@[inline] def rwKey {ctx} (x : Term ctx RowArgs) : Term ctx Idt := Term.field 0 x
@[inline] def rwRow {ctx} (x : Term ctx RowArgs) : Term ctx Task := Term.field 1 x

/-! ## Pieces used more than once -/

@[inline] def pending {ctx} (at_ : Term ctx .instant) : Term ctx Reminder :=
  Term.inj 0 rfl (Term.args1 at_)
@[inline] def sent {ctx} : Term ctx Reminder := Term.inj 1 rfl .nil
@[inline] def mkTask {ctx} (title : Term ctx .str) (r : Term ctx Reminder) : Term ctx Task :=
  Term.rcd (Term.args2 title r)
@[inline] def theUser {ctx} : Term ctx User := Term.inj 0 rfl .nil
@[inline] def anHour {ctx} : Term ctx .duration := Term.op .durationHours (Term.args1 (.int 1))
@[inline] def later {ctx} (t : Term ctx .instant) (d : Term ctx .duration) :
    Term ctx .instant := Term.op .instantAdd (Term.args2 t d)

/-- `table.get(data.tasks, key)`. -/
@[inline] def gotTask {ctx} (d : Term ctx Data) (k : Term ctx Idt) :
    Term ctx (.res Task .nil) :=
  Term.op (.tableGet Idt Task idSimple) (Term.args2 (tasksOf d) k)

/-- `new_id(step, "task")`. -/
@[inline] def newTaskId {ctx} (st : Term ctx Step) : Term ctx Idt :=
  Term.op (.newId str!"task") (Term.args1 (freshOf st))

/-- `is_settled(past, task)`: some event of the past completed or reminded this task. -/
def isSettled {ctx} (past : Term ctx Past) (task : Term ctx Idt) : Term ctx .bool :=
  Term.op1 (.bagAny Timed) (Term.args1 past)
    (.case (eventOf Term.v0)
      (.cons (.bool false)
        (.cons (Term.same Term.v0 task.wk.wk)
          (.cons (Term.same Term.v0 task.wk.wk.wk) .nil))))

/-- The task an event names, whichever constructor it is. -/
def evTask {ctx} (ev : Term ctx Ev) : Term ctx Idt :=
  .case ev (.cons Term.v0 (.cons Term.v0 (.cons Term.v0 .nil)))

/-! ## apply -/

/-- `apply(data, event)`. -/
def applyT : Fn ApplyArgs Data :=
  .case (apEvent Term.v0)
    (.cons
      (Term.rcd (Term.args1 (Term.op (.tableInsert Idt Task idSimple)
        (Term.args3 (tasksOf (apData Term.v3)) Term.v0 (mkTask Term.v1 (pending Term.v2))))))
      (.cons
        (Term.rcd (Term.args1 (Term.op (.tableDelete Idt Task idSimple)
          (Term.args2 (tasksOf (apData Term.v1)) Term.v0))))
        (.cons
          (Term.rcd (Term.args1 (Term.op (.tableInsert Idt Task idSimple)
            (Term.args3 (tasksOf (apData Term.v2)) Term.v0 (mkTask Term.v1 sent)))))
          .nil)))

/-! ## The handlers -/

/-- `add`: who may ask. -/
def addAllows : Fn AddArgs .bool := Term.same (callerOf (adAsk Term.v0)) theUser

/-- `add`: what it needs of the ask. -/
def titleIsNotEmpty : Fn AddArgs .bool := Term.ne (bodyOf (adAsk Term.v0)) (.str str!"")

/-- `add`: the one event it writes. -/
def addEvent : Fn AddArgs Ev :=
  Term.inj 0 rfl (Term.args3
    (newTaskId (adStep Term.v0))
    (bodyOf (adAsk Term.v0))
    (later (nowOf (adStep Term.v0)) anHour))

/-- `complete`: the task is there. -/
def completeWhen : Fn DoneArgs .bool :=
  .case (gotTask (dnData Term.v0) (bodyOf (dnAsk Term.v0)))
    (.cons (.bool true) (.cons (.bool false) .nil))

def completeEvent : Fn DoneArgs Ev :=
  Term.inj 1 rfl (Term.args1 (bodyOf (dnAsk Term.v0)))

/-- `open_tasks`: how many rows there are. -/
def openTasks : Fn DoneArgs .int :=
  Term.op (.tableSize Idt Task idSimple) (Term.args1 (tasksOf (dnData Term.v0)))

/-- `remind`: when a row is due. -/
def remindDue : Fn RowArgs (.opt .instant) :=
  .case (remOf (rwRow Term.v0))
    (.cons (Term.some_ Term.v0) (.cons Term.none_ .nil))

/-- `remind`: the event it writes. -/
def remindEvent : Fn RowArgs Ev :=
  Term.inj 2 rfl (Term.args2 (rwKey Term.v0) (titleOf (rwRow Term.v0)))

/-- `send_mails`: what leaves for each event. -/
def sendMails : Fn Ev (.bag Mail) :=
  .case Term.v0
    (.cons (Term.op (.bagFromList Mail) (Term.args1 (Term.listOf [])))
      (.cons (Term.op (.bagFromList Mail) (Term.args1 (Term.listOf [])))
        (.cons (Term.op (.bagFromList Mail)
          (Term.args1 (Term.listOf [Term.rcd (Term.args1 Term.v1)]))) .nil)))

/-! ## What always holds -/

def noTitleIsEmpty : Fn AlwaysArgs .bool :=
  Term.op1 (.tableAll Idt Task idSimple) (Term.args1 (tasksOf (alData Term.v0)))
    (Term.ne (titleOf Term.v1) (.str str!""))

/-- Each `Added` of the past is settled, or its row still waits as it was told to. -/
def addedWaitsOrIsSettled : Fn AlwaysArgs .bool :=
  Term.op1 (.bagAll Timed) (Term.args1 (alPast Term.v0))
    (.case (eventOf Term.v0)
      (.cons
        (Term.or
          (isSettled (alPast Term.v4) Term.v0)
          (Term.same
            (gotTask (alData Term.v4) Term.v0)
            (Term.ok_ (mkTask Term.v1 (pending (later (atOf Term.v3) anHour))))))
        (.cons (.bool true) (.cons (.bool true) .nil))))

/-- An added task is reminded or done in time. -/
def doneInTime : Fn AlwaysArgs .bool :=
  Term.op1 (.bagAll Timed) (Term.args1 (alPast Term.v0))
    (.case (eventOf Term.v0)
      (.cons (isSettled (alPast Term.v4) Term.v0)
        (.cons (.bool true) (.cons (.bool true) .nil))))

/-! ## Three harder shapes, to see what a question about them costs -/

/-- Is the task there and still waiting? -/
def whenWaiting : Fn DoneArgs .bool :=
  .case (gotTask (dnData Term.v0) (bodyOf (dnAsk Term.v0)))
    (.cons (.case (remOf Term.v0) (.cons (.bool true) (.cons (.bool false) .nil)))
      (.cons (.bool false) .nil))

/-- `tidy(id)`: complete the task and add two follow-ups. The second `Added` reads the row's own
instant, so the `case` cannot be lifted out of it. -/
def threeEvents : List (Fn DoneArgs Ev) :=
  [ Term.inj 1 rfl (Term.args1 (bodyOf (dnAsk Term.v0))),
    Term.inj 0 rfl (Term.args3
      (newTaskId (dnStep Term.v0)) (.str str!"follow up")
      (later (nowOf (dnStep Term.v0)) anHour)),
    Term.inj 0 rfl (Term.args3
      (newTaskId (dnStep Term.v0)) (.str str!"and again")
      (.case (gotTask (dnData Term.v0) (bodyOf (dnAsk Term.v0)))
        (.cons
          (.case (remOf Term.v0)
            (.cons (later Term.v0 (Term.op .durationHours (Term.args1 (.int 2))))
              (.cons (nowOf (dnStep Term.v1)) .nil)))
          (.cons (nowOf (dnStep Term.v1)) .nil)))) ]

/-- The data after a branch: `apply` once for each event, in order. -/
def afterEvents (evs : List (Fn DoneArgs Ev)) : Fn DoneArgs Data :=
  evs.foldl (fun d e => Term.at1 applyT (Term.rcd (Term.args2 d e))) (dnData Term.v0)

@[reducible] def PostponeArgs : Ty :=
  .data "PostponeArgs"
    (.cons "PostponeArgs" (.cons (some "data") Data (.cons (some "by") .duration .nil)) .nil)

/-- `postpone(by)`: every waiting row is due `by` later. -/
def postpone : Fn PostponeArgs Data :=
  Term.rcd (Term.args1
    (Term.op1 (.tableMapValues Idt Task Task idSimple)
      (Term.args1 (tasksOf (Term.field 0 Term.v0)))
      (.case (remOf Term.v1)
        (.cons (mkTask (titleOf Term.v2) (pending (later Term.v0 (Term.field 1 Term.v3))))
          (.cons Term.v1 .nil)))))

@[reducible] def DataArgs : Ty :=
  .data "DataArgs" (.cons "DataArgs" (.cons (some "data") Data .nil) .nil)

/-- No more rows wait than there are. -/
def waitingAtMostAll : Fn DataArgs .bool :=
  Term.le
    (Term.op (.tableSize Idt Task idSimple) (Term.args1
      (Term.op1 (.tableFilter Idt Task idSimple)
        (Term.args1 (tasksOf (Term.field 0 Term.v0)))
        (.case (remOf Term.v1) (.cons (.bool true) (.cons (.bool false) .nil))))))
    (Term.op (.tableSize Idt Task idSimple) (Term.args1 (tasksOf (Term.field 0 Term.v0))))

end Tazuna.Sample

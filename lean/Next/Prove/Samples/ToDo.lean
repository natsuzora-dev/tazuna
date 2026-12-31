import Next.Ask.Sample
import Next.Prove.Question

/-! Every question of the to-do service of `Ask.Sample`: each branch that changes something, against
each rule it can break; and the same with a mistake in the spec. -/

namespace Tazuna.Prove.ToDo

open Tazuna.Core Tazuna.Ask Tazuna.Sample

/-- The service, or one with a mistake in it. -/
structure Spec where
  name : String := "to_do"
  /-- how long after it is added a task is reminded of, in hours -/
  remindAfter : Int := 1
  completeRemoves : Bool := true
  remindedIsSent : Bool := true
  titleIsRequired : Bool := true
  /-- the deadline: how late a reminder may be, in milliseconds -/
  late : Int := lateness
  addedWaits : Bool := true
  /-- where the mistake has to show, and nowhere else: written down before it was run -/
  foreseen : List (String × String) := []

def mistakes : List Spec :=
  [{ name := "the reminder is two hours ahead", remindAfter := 2
     foreseen := [("add", "an added task waits or is settled"), ("add", "the new task is open")] },
   { name := "complete leaves the row", completeRemoves := false
     foreseen := [("complete", "the task is gone")] },
   { name := "an empty title is let in", titleIsRequired := false
     foreseen := [("add", "no title is empty")] },
   { name := "the deadline is a minute shorter", late := 0
     foreseen := [("clock", "reminded or done in time")] },
   { name := "a reminded task still waits", remindedIsSent := false
     foreseen := [("remind", "time can always go on")] },
   { name := "nothing says that an added task waits", addedWaits := false
     foreseen := [("clock", "reminded or done in time")] }]

variable {ctx : List Ty} (sp : Spec)

def apply (d : Term ctx Data) (e : Term ctx Ev) : Term ctx Data :=
  .case e
    (.cons
      (Term.rcd (Term.args1 (Term.op (.tableInsert Idt Task idSimple)
        (Term.args3 (tasksOf d.wk3) Term.v0 (mkTask Term.v1 (pending Term.v2))))))
      (.cons
        (if sp.completeRemoves then
          Term.rcd (Term.args1 (Term.op (.tableDelete Idt Task idSimple)
            (Term.args2 (tasksOf d.wk) Term.v0)))
         else d.wk)
        (.cons
          (if sp.remindedIsSent then
            Term.rcd (Term.args1 (Term.op (.tableInsert Idt Task idSimple)
              (Term.args3 (tasksOf d.wk2) Term.v0 (mkTask Term.v1 sent))))
           else d.wk2)
          .nil)))

/-! ## What the engine asks of every service -/

def after (t : Term ctx .instant) (ms : Int) : Term ctx .instant :=
  later t (Term.op .durationMilliseconds (Term.args1 (.int ms)))

def notAfter (a b : Term ctx .instant) : Term ctx .bool := Term.not (Term.op .instantIsAfter (Term.args2 a b))

def isBefore (a b : Term ctx .instant) : Term ctx .bool := Term.op .instantIsBefore (Term.args2 a b)

/-- The past with this event at this instant. -/
def push (p : Term ctx Past) (at_ : Term ctx .instant) (e : Term ctx Ev) : Term ctx Past :=
  Term.op (.bagInsert Timed) (Term.args2 p (Term.rcd (Term.args2 at_ e)))

def pastIsPast (p : Term ctx Past) (now : Term ctx .instant) : Term ctx .bool :=
  Term.op1 (.bagAll Timed) (Term.args1 p) (notAfter (atOf Term.v0) now.wk)

/-- The id this step makes is in no row and no event. -/
def idIsNew (d : Term ctx Data) (p : Term ctx Past) (id : Term ctx Idt) : List (Term ctx .bool) :=
  [Term.op1 (.tableAll Idt Task idSimple) (Term.args1 (tasksOf d)) (Term.ne Term.v0 id.wk2),
   Term.op1 (.bagAll Timed) (Term.args1 p) (Term.ne (evTask (eventOf Term.v0)) id.wk)]

def due (t : Term ctx Task) : Term ctx (.opt .instant) :=
  .case (remOf t) (.cons (Term.some_ Term.v0) (.cons Term.none_ .nil))

/-- A row that is due may still wait: its timer is not late yet. -/
def noRowIsLate (d : Term ctx Data) (now : Term ctx .instant) : Term ctx .bool :=
  Term.op1 (.tableAll Idt Task idSimple) (Term.args1 (tasksOf d))
    (.case (due Term.v1)
      (.cons (notAfter now.wk3 (after Term.v0 lateness)) (.cons (.bool true) .nil)))

/-- The clock may go on: no row is at the end of what its timer is given. -/
def mayGoOn (d : Term ctx Data) (now : Term ctx .instant) : Term ctx .bool :=
  Term.op1 (.tableAll Idt Task idSimple) (Term.args1 (tasksOf d))
    (.case (due Term.v1)
      (.cons (isBefore now.wk3 (after Term.v0 lateness)) (.cons (.bool true) .nil)))

/-- An added task is reminded or done in time: judged where the time was up before `now`. -/
def inTime (p : Term ctx Past) (now : Term ctx .instant) : Term ctx .bool :=
  Term.op1 (.bagAll Timed) (Term.args1 p)
    (.case (eventOf Term.v0)
      (.cons (Term.imp (isBefore (after (atOf Term.v3) (3600000 + sp.late)) now.wk.wk3)
          (isSettled p.wk.wk3 Term.v0))
        (.cons (.bool true) (.cons (.bool true) .nil))))

/-- What the firing left at the row is not what was there, and is due later. -/
def timeGoesOn (d : Term ctx Data) (key : Term ctx Idt) (row : Term ctx Task) : Term ctx .bool :=
  .case (gotTask d key)
    (.cons (Term.and (Term.ne Term.v0 row.wk)
        (.case (due Term.v0)
          (.cons (.case (due row.wk2)
              (.cons (isBefore Term.v0 Term.v1) (.cons (.bool true) .nil)))
            (.cons (.bool true) .nil))))
      (.cons (.bool true) .nil))

/-! ## The questions -/

def always (d : Term ctx Data) (p : Term ctx Past) : List (String × Term ctx .bool) :=
  let x : Term ctx AlwaysArgs := Term.rcd (Term.args2 d p)
  ("no title is empty", Term.at1 noTitleIsEmpty x) ::
    if sp.addedWaits then [("an added task waits or is settled", Term.at1 addedWaitsOrIsSettled x)] else []

/-- All that holds of a state at an instant. -/
def rules (d : Term ctx Data) (p : Term ctx Past) (now : Term ctx .instant) :
    List (String × Term ctx .bool) :=
  always sp d p ++
    [("no row is made too late", noRowIsLate d now), ("reminded or done in time", inTime sp p now)]

abbrev state : Unknowns := [("data", Data), ("past", Past), ("now", .instant), ("fresh", .fresh)]

section

variable {us : Unknowns}

private abbrev In (us : Unknowns) : List Ty := state.tys ++ us.tys

private def d : Term (In us) Data := Term.v0
private def p : Term (In us) Past := Term.v1
private def now : Term (In us) .instant := Term.v2
private def step : Term (In us) Step := Term.rcd (Term.args2 Term.v2 Term.v3)

/-- A move that writes one event: the rules, and what else has to hold after it. -/
private def writes (name : String) (us : Unknowns) (extra : List (Term (In us) .bool))
    (e : Term (In us) Ev) (more : List (String × Term (In us) .bool)) : List Question :=
  let d' : Term (In us) Data := apply sp d e
  (rules sp d' (push p now e) now ++ more).map fun (rule, g) =>
    { move := name, rule, us := state ++ us, goal := g
      premises := pastIsPast p now :: idIsNew d p (newTaskId step) ++ (rules sp d p now).map (·.2) ++ extra }

end

private abbrev addUs : Unknowns := [("ask", Ask .str)]
private abbrev doneUs : Unknowns := [("ask", Ask Idt)]
private abbrev rowUs : Unknowns := [("key", Idt), ("row", Task)]

def add : List Question :=
  let ask : Term (In addUs) (Ask .str) := Term.v4
  let e : Term (In addUs) Ev := Term.inj 0 rfl (Term.args3 (newTaskId step) (bodyOf ask)
    (later now (Term.op .durationHours (Term.args1 (.int sp.remindAfter)))))
  writes sp "add" addUs
    (Term.same (callerOf ask) theUser :: if sp.titleIsRequired then [Term.ne (bodyOf ask) (.str str!"")] else [])
    e [("the new task is open", Term.same (gotTask (apply sp d e) (newTaskId step))
      (Term.ok_ (mkTask (bodyOf ask) (pending (later now anHour)))))]

def complete : List Question :=
  let ask : Term (In doneUs) (Ask Idt) := Term.v4
  let e : Term (In doneUs) Ev := Term.inj 1 rfl (Term.args1 (bodyOf ask))
  writes sp "complete" doneUs
    [Term.same (callerOf ask) theUser, Term.ne (gotTask d (bodyOf ask)) (Term.err_ Term.nilV)]
    e [("the task is gone", Term.same (gotTask (apply sp d e) (bodyOf ask)) (Term.err_ Term.nilV))]

def remind : List Question :=
  let key : Term (In rowUs) Idt := Term.v4
  let row : Term (In rowUs) Task := .var (.there (.there (.there (.there (.there .here)))))
  let e : Term (In rowUs) Ev := Term.inj 2 rfl (Term.args2 key (titleOf row))
  writes sp "remind" rowUs
    [Term.same (gotTask d key) (Term.ok_ row),
      .case (due row) (.cons (notAfter Term.v0 now.wk) (.cons (.bool false) .nil))]
    e [("time can always go on", timeGoesOn (apply sp d e) key row)]

def clock : List Question :=
  let d : Term state.tys Data := Term.v0
  let p : Term state.tys Past := Term.v1
  let now : Term state.tys .instant := Term.v2
  [{ move := "clock", rule := "reminded or done in time", us := state
     goal := inTime sp p (after now 1)
     premises := [pastIsPast p now, mayGoOn d now] ++ (rules sp d p now).map (·.2) }]

def questions : List Question := add sp ++ complete sp ++ remind sp ++ clock sp

#guard (questions {}).length == 16

end Tazuna.Prove.ToDo

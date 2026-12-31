import Next.Questions.Samples.Write

/-! Each branch tells whether it is open, and bookings are taken for those that are, as far as is known. -/

namespace Tazuna.Questions.Sign

open Tazuna.Core Tazuna.Meaning

@[reducible] def Wish : Ty := .data "Sign" (.cons "Open" .nil (.cons "Closed" .nil .nil))
@[reducible] def Turn3 : Fields :=
  .cons (some "branch") .id (.cons (some "to") Wish (.cons (some "number") .int .nil))
@[reducible] def SignTurned : Ty := .record "SignTurned" Turn3
@[reducible] def topics : Topics := [⟨"signs", SignTurned⟩]
@[reducible] def signs : topics.One := ⟨0, by decide⟩

variable {ctx : List Ty}

def branchOf (t : Term ctx SignTurned) : Term ctx .id := Term.field 0 t
def numberOf (t : Term ctx SignTurned) : Term ctx .int := Term.field 2 t

structure Mistakes where
  /-- the spec as it was first written has no rule that says so -/
  countsAreTold : Bool := true
  numberStays : Bool := false
  notCounted : Bool := false

/-! ## Branches -/

namespace Branches

@[reducible] def Data : Ty := .record "Data" (.cons (some "turns") (.table .id .int) .nil)
@[reducible] def Event : Ty := .data "Event" (.cons "Turned" Turn3 .nil)
@[reducible] def Staff : Ty := .data "Staff" (.cons "Staff" .nil .nil)
@[reducible] def Turn : Ty := .record "Turn" (.cons (some "branch") .id (.cons (some "to") Wish .nil))

def turns (d : Term ctx Data) : Term ctx (.table .id .int) := Term.field 0 d

variable (m : Mistakes)

def turnSign : Command Data Event where
  name := "turn_sign"
  caller := Staff
  payload := Turn
  refusal := .nil
  allows := fn1 fun x => Term.same (who x) (Term.inj 0 rfl .nil)
  requires := []
  events := tree fun d ask _ => .let_
    (.case (rowOf (turns d) (Term.field 0 (what ask)))
      (on1 (fun last => if m.numberStays then last else Term.add last (.int 1)) (on1 (fun _ => .int 1) .nil)))
    (.leaf (.ok [Term.inj 0 rfl (Term.args3 (Term.field 0 (what ask)) (Term.field 1 (what ask)) Term.v0)]))
  ensures := []

def service : Service topics where
  name := "branches"
  start := Term.rcd (Term.args1 rows0)
  apply := fn2 fun d e => .case e (on3 (fun branch _ number =>
    if m.notCounted then d else Term.rcd (Term.args1 (rowPut (turns d) branch number))) .nil)
  commands := [turnSign m]
  outputs := [{
    topic := signs
    promises := [⟨"numbers_go_up", fn3 fun turn _ past => allIn (Term.history past signs) fun earlier =>
      Term.or (Term.ne (branchOf (Term.message earlier)) (branchOf turn))
        (Term.lt (numberOf (Term.message earlier)) (numberOf turn))⟩]
    messages := fn1 fun e => .case e (on3 (fun branch to number =>
      Term.bagOf [Term.rcd (Term.args3 branch to number)]) .nil) }]
  always := if m.countsAreTold then
    [⟨"no_number_told_is_above_the_count", fn2 fun d own => allIn (Term.history (sentOf own) signs) fun told =>
      .case (rowOf (turns d) (branchOf (Term.message told)))
        (on1 (fun last => Term.le (numberOf (Term.message told)) last) (on1 (fun _ => no) .nil))⟩]
    else []

end Branches

/-! ## Bookings -/

namespace Bookings

@[reducible] def Data : Ty := .record "Data"
  (.cons (some "signs") (.table .id SignTurned) (.cons (some "seats") (.table .id .id) .nil))
@[reducible] def Event : Ty := .data "Event"
  (.cons "SignHeard" (.cons (some "turn") SignTurned .nil)
  (.cons "Booked" (.cons (some "booking") .id (.cons (some "branch") .id .nil)) .nil))
@[reducible] def Guest : Ty := .data "Guest" (.cons "Guest" .nil .nil)
@[reducible] def Refusal : Ty := .data "Refusal" (.cons "NotOpen" .nil .nil)

def signsOf (d : Term ctx Data) : Term ctx (.table .id SignTurned) := Term.field 0 d
def seats (d : Term ctx Data) : Term ctx (.table .id .id) := Term.field 1 d

def service : Service topics where
  name := "bookings"
  data := Data
  event := Event
  start := Term.rcd (Term.args2 rows0 rows0)
  apply := fn2 fun d e => .case e
    (on1 (fun turn => Term.rcd (Term.args2 (rowPut (signsOf d) (branchOf turn) turn) (seats d)))
    (on2 (fun booking branch => Term.rcd (Term.args2 (signsOf d) (rowPut (seats d) booking branch))) .nil))
  hears := [{
    name := "hear_signs"
    topic := signs
    lateBy := .atMost 300000
    events := tree fun d turn _ => .case (rowOf (signsOf d) (branchOf turn))
      (arm1 (fun known => .ite (Term.le (numberOf turn) (numberOf known)) (.leaf [])
        (.leaf [Term.inj 0 rfl (Term.args1 turn)]))
      (arm1 (fun _ => .leaf [Term.inj 0 rfl (Term.args1 turn)]) .nil)) }]
  commands := [{
    name := "book"
    caller := Guest
    payload := .id
    refusal := Refusal
    allows := fn1 fun x => Term.same (who x) (Term.inj 0 rfl .nil)
    requires := []
    events := tree fun d ask step => .case (rowOf (signsOf d) (what ask))
      (arm1 (fun turn => .case (Term.field 1 turn : Term _ Wish)
        (arm0 (.leaf (.ok [Term.inj 1 rfl (Term.args2 (newId str!"booking" step) (what ask))]))
        (arm0 (.leaf (.error (Term.inj 0 rfl .nil))) .nil)))
      (arm1 (fun _ => .leaf (.error (Term.inj 0 rfl .nil))) .nil))
    ensures := [] }]

end Bookings

def spec (m : Mistakes := {}) : Spec where
  topics := topics
  services := [Branches.service m, Bookings.service]
  externals := []

#guard (unfit spec).isEmpty

end Tazuna.Questions.Sign

import Tazuna.Semantics.StepRen

/-! The steps in progress a step's cascade passes in the semantics' order: where the cascade starts (`begins`), and
each step in progress `settle` reaches from there. explore checks two
waiting own effects of a commute target at each of them, reading them off the one run of the step (`stepStates`,
which is `step` with them, `stepStates_eq`). Related states on related inputs pass related steps in progress
(`begins_ren`, `cascadeStates_ren`). -/

namespace Tazuna.Ir.Step

variable (T : List TypeDecl) {v : ServiceV}

/-- The steps in progress the cascade passes from `a` in the semantics' order: `a`, then after each internal step
the one it reaches, until no own effect waits, the fuel ends or an internal step faults. -/
def cascadeStates (fuel : Nat) (a : Acc v) : List (Acc v) := (Diamond.firstRun (ownSys T v) fuel a).1

/-- `finish` that also gives the steps in progress the cascade passes. -/
def finishStates (s0 : State v) (a : Except Fault (Acc v)) : Result v × List (Acc v) :=
  match a with
  | .error f => (⟨s0, .fault f, [], []⟩, [])
  | .ok a =>
    let r := Diamond.firstRun (ownSys T v) v.cascadeNat a
    (match r.2 with
      | .error f => ⟨s0, .fault f, [], []⟩
      | .ok a => match invariants a.state with
        | b :: bs => ⟨s0, .fault (.invariant (b :: bs)), [], []⟩
        | [] => ⟨a.state, .accepted, a.events, a.out⟩, r.1)

theorem finishStates_eq (s0 : State v) (a : Except Fault (Acc v)) :
    finishStates T s0 a = (finish T s0 a, a.toOption.elim [] (cascadeStates T v.cascadeNat)) := by
  cases a with
  | error f => rfl
  | ok a => rfl

/-- `step` that also gives the steps in progress its cascade passes, from where it starts (`begins`). -/
def stepStates (s : State v) (x : Input v) : Result v × List (Acc v) :=
  match begin T s x with
  | .done r => (r, [])
  | .cascade s0 a => finishStates T s0 a

theorem stepStates_eq (s : State v) (x : Input v) :
    stepStates T s x = (step T v s x, (begins T s x).elim [] (cascadeStates T v.cascadeNat)) := by
  simp only [stepStates, step, begins]
  cases begin T s x with
  | done r => rfl
  | cascade s0 a => exact finishStates_eq T s0 a

section Ren
variable {T} {R : Ren}

theorem toOption_ren {x x' : Except Fault (Acc v)} (h : ExRen R x x') : Option.Rel (AccRen R) x.toOption x'.toOption := by
  match x, x', h with
  | .error _, .error _, _ => exact .none
  | .ok _, .ok _, h => exact .some h

variable (ho : Ordered T v) (hmo : R.ctr.Mono)
include ho hmo

/-- Related states on related inputs start related cascades, or none on both sides (`step_ren`). -/
theorem begins_ren {s s' : State v} (hs : StateRen R s s') {x x' : Input v} (hx : Input.Ren R x x') :
    Option.Rel (AccRen R) (begins T s x) (begins T s' x') := by
  have h := begin_ren ho hmo hs hx
  simp only [begins]
  revert h
  generalize begin T s x = b
  generalize begin T s' x' = b'
  intro h
  match b, b', h with
  | .done _, .done _, _ => exact .none
  | .cascade _ _, .cascade _ _, ⟨_, ha⟩ => exact toOption_ren ha

/-- Related steps in progress pass related steps in progress, one for one. -/
theorem cascadeStates_ren (fuel : Nat) {a a' : Acc v} (ha : AccRen R a a') :
    Forall2 (AccRen R) (cascadeStates T fuel a) (cascadeStates T fuel a') :=
  (cascade_ren ho hmo fuel ha).1

end Ren

end Tazuna.Ir.Step

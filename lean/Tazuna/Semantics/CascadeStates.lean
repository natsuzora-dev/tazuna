import Tazuna.Semantics.StepShift

/-! The steps in progress a step's cascade can pass: from where the cascade starts (`begins`), every step in progress
that some order of its internal steps reaches within the cascade's fuel (`Diamond.Within`). explore checks two waiting
own effects of a commute target at each of them, reading them off the one run of the step (`stepStates`, which is
`step` with them, `stepStates_eq`), which picks the semantics' order among them. Related states on related inputs pass
related steps in progress (`begins_ren`, `cascadeStates_ren`). -/

namespace Tazuna.Ir.Step

variable (T : List TypeDecl) {v : ServiceV}

/-- The steps in progress the cascade can pass from `a`: `a`, and after each internal step of any order, the one it
reaches, until no own effect waits, the fuel ends or an internal step faults (`Diamond.mem_reachRun`). -/
def cascadeStates (fuel : Nat) (a : Acc v) : List (Acc v) := (Diamond.reachRun (ownSys T v) fuel a).1

/-- How many orders of its internal steps the cascade of a step from `s` on `x` can run within its fuel, each ending
where no own effect waits, the fuel ends or an internal step faults: 1 for a step that starts no cascade. -/
def cascadeOrders (s : State v) (x : Input v) : Nat :=
  (begins T s x).elim 1 fun a => (Diamond.reachRun (ownSys T v) v.cascadeNat a).2.2

/-- `finish` that also gives the steps in progress the cascade can pass and how many orders it can run. -/
def finishStates (s0 : State v) (a : Except Fault (Acc v)) : Result v × List (Acc v) × Nat :=
  match a with
  | .error f => (ended s0 (.error f), [], 1)
  | .ok a => let r := Diamond.reachRun (ownSys T v) v.cascadeNat a; (ended s0 r.2.1, r.1, r.2.2)

theorem finishStates_eq (s0 : State v) (a : Except Fault (Acc v)) :
    finishStates T s0 a = (finish T s0 a, a.toOption.elim [] (cascadeStates T v.cascadeNat),
      a.toOption.elim 1 fun a => (Diamond.reachRun (ownSys T v) v.cascadeNat a).2.2) := by
  cases a with
  | error f => rfl
  | ok a =>
    simp only [finishStates, finish, cascadeStates, settle, bind, Except.bind, Option.elim, Except.toOption,
      Diamond.reachRun_first]

/-- `step` that also gives the steps in progress its cascade can pass, from where it starts (`begins`), and how many
orders it can run (`cascadeOrders`). -/
def stepStates (s : State v) (x : Input v) : Result v × List (Acc v) × Nat :=
  match begin T s x with
  | .done h => (⟨base s x, .halted h, [], []⟩, [], 1)
  | .cascade a => finishStates T (base s x) a

theorem stepStates_eq (s : State v) (x : Input v) :
    stepStates T s x =
      (step T v s x, (begins T s x).elim [] (cascadeStates T v.cascadeNat), cascadeOrders T s x) := by
  simp only [stepStates, step, begins, cascadeOrders]
  cases begin T s x with
  | done h => rfl
  | cascade a => exact finishStates_eq T _ a

section Renaming
variable {T} {R : Renaming}

theorem toOption_ren {x x' : Except Fault (Acc v)} (h : ExRen R x x') : Option.Rel (AccRen R) x.toOption x'.toOption := by
  match x, x', h with
  | .error _, .error _, _ => exact .none
  | .ok _, .ok _, h => exact .some h

variable (ho : Ordered T v) (hmo : R.ctr.Mono)
include ho hmo

/-- Related states on related inputs start related cascades, or none on both sides (`step_ren`). -/
theorem begins_ren {s s' : State v} (hs : StateRen R s s') {x x' : Input v} (hx : Input.Renaming R x x') :
    Option.Rel (AccRen R) (begins T s x) (begins T s' x') := by
  have h := begin_ren ho hmo hs hx
  simp only [begins]
  revert h
  generalize begin T s x = b
  generalize begin T s' x' = b'
  intro h
  match b, b', h with
  | .done _, .done _, _ => exact .none
  | .cascade _, .cascade _, ha => exact toOption_ren ha

/-- Related steps in progress can pass related steps in progress, one for one: the same internal step of each ends in
related steps in progress or faults on both sides (`runOwn_ren`). -/
theorem cascadeStates_ren : (fuel : Nat) → {a a' : Acc v} → AccRen R a a' →
    Forall2 (AccRen R) (cascadeStates T fuel a) (cascadeStates T fuel a')
  | fuel, a, a', ha => by
    have hown := ha.2.2.2
    have hl : a.own.length = a'.own.length := forall2_length hown
    unfold cascadeStates Diamond.reachRun
    by_cases h : (ownSys T v).len a = 0
    · have h' : (ownSys T v).len a' = 0 := by simpa [ownSys, hl] using h
      simp only [h, h', ↓reduceDIte]
      exact ⟨ha, trivial⟩
    · have h' : ¬ (ownSys T v).len a' = 0 := by simpa [ownSys, hl] using h
      simp only [h, h', ↓reduceDIte]
      match fuel with
      | 0 => exact ⟨ha, trivial⟩
      | n + 1 =>
        refine ⟨ha, forall2_flatMap_fst (forall2_ofFn hl fun i => ?_)⟩
        obtain ⟨e', he', hee⟩ := forall2_getElem? hown (i := i) (List.getElem?_eq_getElem i.2)
        have hp := runOwn_ren (T := T) ho hmo (a := { a with own := a.own.eraseIdx i })
          (a' := { a' with own := a'.own.eraseIdx (Fin.cast hl i : Nat) })
          ⟨ha.1, ha.2.1, ha.2.2.1, forall2_eraseIdx hown i⟩ hee
        obtain rfl : a'.own[(Fin.cast hl i : Nat)] = e' := by
          rw [List.getElem?_eq_getElem (by simp [← hl])] at he'; simpa using he'
        simp only [ownSys]
        revert hp
        generalize runOwn T { a with own := a.own.eraseIdx i } a.own[i] = y
        generalize runOwn T { a' with own := a'.own.eraseIdx (Fin.cast hl i : Nat) } a'.own[(Fin.cast hl i : Nat)] = y'
        intro hp
        match y, y', hp with
        | .ok _, .ok _, hp => exact cascadeStates_ren n hp
        | .error _, .error _, _ => trivial

end Renaming

end Tazuna.Ir.Step

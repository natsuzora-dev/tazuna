import Tazuna.Smt.UnitImage
import Tazuna.Smt.StepNoGap
import Tazuna.Smt.Prove
import Tazuna.Smt.Cover
import Tazuna.Smt.DeadlineStep

/-! prove asks about each kind of step over the service that has only that kind, which runs a part of the program. What such a unit is asked
is worked out from what it is made of alone. -/

namespace Tazuna.Smt

open Tazuna.Ir

structure StepUnit extends UnitValue where
  canonical : program.Canonical
  program_sound : program.Sound
  sound : v.Sound

namespace StepUnit
variable (u : StepUnit)

instance : Runnable u.v := u.sound.runnable

/-- Units made of the same parts are one unit, whatever programs they were cut from. -/
theorem parts_inj {u u' : StepUnit} (h : u.parts = u'.parts) : u = u' := by
  obtain ⟨x, c, t, s⟩ := u
  obtain ⟨y, c', _, _⟩ := u'
  obtain rfl := UnitValue.parts_inj ⟨c, s.checked.dataPlain, s.checked.declarationsGround, s.checked.machinesGround⟩ c' h
  rfl

/-- The unit of one kind of a checked service's steps, over the part of the program its functions run. -/
def of {T : Program} {K : Closed T} {v : ServiceV T} (hT : T.Sound) (s : v.Sound) (sl : Slots v) (k : StepKind v) (h : (v.only k).KeptBy K) : StepUnit where
  toUnitValue := .of sl k h
  canonical := K.canonical_program
  program_sound := K.sound hT
  sound := (s.only k).cut h

/-- What a unit's steps are asked, worked out from the unit. -/
structure Asked where
  lf : LayoutFacts u.v
  L : Layout u.program
  L_eq : L = Layout.ofService lf u.slots
  senv : ServiceEnv L u.v lf
  coded : StateCoded L lf
  slot : u.kind.Slot senv.nT
  asked : (⟨⟨u.kind, slot⟩, stateWidth u.v⟩ : SymInput lf senv.nT) ∈ proveInputs u.v lf senv.nT (stateWidth u.v)
  step : {a // stepAsk L u.v senv u.sound.checked coded ⟨⟨u.kind, slot⟩, stateWidth u.v⟩ = a}
  qs : {p // questions L u.v senv u.sound.checked coded ⟨⟨u.kind, slot⟩, stateWidth u.v⟩ = p}
  /-- What the unit's deadlines encode to, in their order. -/
  codes : {xs : Array (Sigma fun d => DeadlineCode L d) // xs = senv.code.deadlines.toSigma.toArray}

/-- Check passed the service, so each of its functions has terms and none of the unit's lacks them. -/
def ask (hk : u.kind.writes = true) : Except String u.Asked :=
  let lf := LayoutFacts.ofService u.sound u.program_sound u.program.uses
  let L := Layout.ofService lf u.slots
  match ServiceEnv.of L u.v u.sound.checked.termTys lf with
  | .error _ => .error "a unit of a checked service holds a function with no terms"
  | .ok senv =>
    have coded := stateCoded_ofService u.sound.checked lf
    match h : u.kind.firstSlot senv.nT with
    | none => .error "a unit of a checked service has no room for a request that its step answers"
    | some slot =>
      let inp : SymInput lf senv.nT := ⟨⟨u.kind, slot⟩, stateWidth u.v⟩
      let step := stepAsk L u.v senv u.sound.checked coded inp
      .ok { lf, L, L_eq := rfl, senv, coded, slot
            asked := mem_proveInputs.2 ⟨⟨hk, rfl⟩, StepKind.atFirst_firstSlot h⟩
            step := ⟨step, rfl⟩, qs := ⟨questionsOf L u.v senv inp step, rfl⟩, codes := ⟨_, rfl⟩ }

namespace Asked
variable {u} (a : u.Asked)

/-- The one step the unit is asked about: a response's answers the first request pending. -/
abbrev inp : SymInput a.lf a.senv.nT := ⟨⟨u.kind, a.slot⟩, stateWidth u.v⟩

abbrev Question : Type := Smt.Question a.L u.v a.lf a.senv.nT

theorem code_at (j : Nat) : (a.codes.1[j]?).map (·.1) = u.v.deadlines[j]? := by
  rw [a.codes.2, List.getElem?_toArray, ← List.getElem?_map]
  exact congrArg (·[j]?) (PerItem.toSigma_fst _)

theorem codes_size : a.codes.1.size = u.v.deadlines.length := by
  rw [a.codes.2, List.size_toArray, ← List.length_map (f := Sigma.fst)]
  exact congrArg List.length (PerItem.toSigma_fst _)

theorem code_ok (j : Fin a.codes.1.size) : a.codes.1[j].2.Ok a.senv.tab := by
  have h : a.codes.1[j] ∈ a.codes.1 := Array.getElem_mem j.2
  exact a.senv.ok.code.deadlines _ (List.mem_toArray.1 ((congrArg (a.codes.1[j] ∈ ·) a.codes.2).mp h))

/-- The questions about the unit's deadline at `j`. -/
def deadline (j : Fin a.codes.1.size) : DeadlineQuestions :=
  let x := a.codes.1[j]
  deadlineQuestions a.L u.sound.checked a.coded a.senv x.1 x.2 (a.code_ok j)
    a.inp a.step.1 a.step.2

theorem deadline_eq (j : Fin a.codes.1.size) : a.deadline j = deadlineQuestions a.L u.sound.checked a.coded a.senv a.codes.1[j].1 a.codes.1[j].2
    (a.code_ok j) a.inp _ rfl := deadlineQuestions_ask ..

end Asked

end StepUnit

end Tazuna.Smt

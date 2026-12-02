import Tazuna.Semantics.StepShift

/-! The step does not read the order a bag or table is stored in, nor where time starts: `step_ren` with the renaming
that keeps every name and moves every instant by `d` (`Renaming.shifted d`), which keeps the counters' order. Two states
are the same up to that order and the shift when they relate under it with the same counter and next wire id
(`StateShift`); stepping such states on such inputs gives such results (`step_shift`), and with no shift that is
`step_same`, which verify's replay rests on. -/

namespace Tazuna.Ir

/-- The renaming that keeps every counter and moves every instant by `d` milliseconds. -/
def PartialBijection.shifted (d : Int) : PartialBijection := { PartialBijection.refl with shift := d }

theorem PartialBijection.shifted_rel {d : Int} {a b : Nat} (h : (PartialBijection.shifted d).rel a b) : a = b := h

/-- The renaming that keeps every counter and every wire id and moves every instant by `d`. -/
def Renaming.shifted (d : Int) : Renaming := ⟨PartialBijection.shifted d, PartialBijection.refl⟩

/-- The renaming that keeps every counter, every wire id and every instant. -/
abbrev Renaming.refl : Renaming := Renaming.shifted 0

/-- Values the same up to the order their bags and tables are stored in. -/
abbrev Ty.Same (t : Ty) : t.den0 → t.den0 → Prop := Ty.rel0 PartialBijection.refl t

theorem Ty.same_of_deq {t : Ty} (hc : t.comparable = true) {x y : t.den0} (h : t.deq0 x y = true) : Ty.Same t x y :=
  Ty.rel0_deq_right hc (Ty.rel0_refl t hc x) h

namespace Step

section Machine
variable {r e : Ty}

/-- Instances the same up to order and a time shift, item by item. -/
abbrev Insts.Shift (d : Int) {m : MachineV r e} : List (Instance m) → List (Instance m) → Prop :=
  Insts.Renaming (PartialBijection.shifted d)

abbrev Machines.Shift (d : Int) {ms : List (MachineV r e)} : Machines ms → Machines ms → Prop :=
  Machines.Renaming (PartialBijection.shifted d)

/-- Instances the same up to order, item by item. -/
abbrev Machines.Same {ms : List (MachineV r e)} : Machines ms → Machines ms → Prop := Machines.Shift 0

end Machine

variable {v : ServiceV} {d : Int} {T : List TypeDecl}

/-- States the same up to the order their bags and tables are stored in and the time shift `d`. -/
def StateShift (d : Int) (s s' : State v) : Prop :=
  Ty.rel0 (PartialBijection.shifted d) v.records s.records s'.records ∧ Machines.Shift d s.machines s'.machines ∧
    Forall2 (Pending.Rel (Renaming.shifted d)) s.pending s'.pending ∧ (PartialBijection.shifted d).point .ms s.now s'.now ∧
    s.fresh = s'.fresh ∧ s.nextId = s'.nextId

/-- States the same up to the order their bags and tables are stored in. -/
abbrev StateSame (s s' : State v) : Prop := StateShift 0 s s'

/-- Outcomes the same up to order and a time shift: the same fault on both sides, or the same outcome with related
  values. -/
abbrev Outcome.Shift (d : Int) : Outcome → Outcome → Prop := Outcome.Renaming (Renaming.shifted d)

/-- Outcomes the same up to order. -/
abbrev Outcome.Same : Outcome → Outcome → Prop := Outcome.Shift 0

/-- Results the same up to order and a time shift. -/
def ResultShift (d : Int) (r r' : Result v) : Prop :=
  StateShift d r.state r'.state ∧ Outcome.Shift d r.outcome r'.outcome ∧
    Forall2 (Ty.rel0 (PartialBijection.shifted d) v.event) r.events r'.events ∧ Forall2 (OutLine.Rel (Renaming.shifted d)) r.out r'.out

/-- Results the same up to order. -/
abbrev ResultSame (r r' : Result v) : Prop := ResultShift 0 r r'

/-- Inputs the same up to the order of their values' bags and tables and the time shift `d`. -/
abbrev Input.Shift (d : Int) : Input v → Input v → Prop := Input.Renaming (Renaming.shifted d)

/-- Inputs the same up to the order of their values' bags and tables. -/
abbrev Input.Same : Input v → Input v → Prop := Input.Shift 0

theorem StateShift.ren {s s' : State v} (h : StateShift d s s') : StateRen (Renaming.shifted d) s s' := by
  obtain ⟨hrec, hmach, hpend, hnow, hf, hn⟩ := h
  exact ⟨hrec, hmach, hpend, hnow, fun k => show _ = _ by rw [hf], fun k => show _ = _ by rw [hn]⟩

theorem StateRen.shift {s s' : State v} (h : StateRen (Renaming.shifted d) s s') : StateShift d s s' := by
  obtain ⟨hrec, hmach, hpend, hnow, hf, hn⟩ := h
  exact ⟨hrec, hmach, hpend, hnow, hf 0, hn 0⟩

/-- The step reads no bag's or table's order and no origin of time: from states the same up to that order and the
time shift `d`, on inputs the same up to them, it steps to results the same up to them, item by item. -/
theorem step_shift (ho : Ordered T v) {s s' : State v} (hs : StateShift d s s') {x x' : Input v}
    (hx : Input.Shift d x x') : ResultShift d (step T v s x) (step T v s' x') := by
  obtain ⟨hst, hout, hev, hol⟩ := step_ren ho (PartialBijection.mono_of_eq PartialBijection.shifted_rel) hs.ren hx
  exact ⟨hst.shift, hout, hev, hol⟩

/-- The step reads no bag's or table's order: from states the same up to that order, on inputs the same up to it, it
steps to results the same up to it, item by item. -/
theorem step_same (ho : Ordered T v) {s s' : State v} (hs : StateSame s s') {x x' : Input v} (hx : Input.Same x x') :
    ResultSame (step T v s x) (step T v s' x') :=
  step_shift ho hs hx

end Step

end Tazuna.Ir

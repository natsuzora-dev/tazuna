import Tazuna.Semantics.StepShift

namespace Tazuna.Ir

variable {T : Program}

def ValRen.shifted (d : Int) : ValRen := { ValRen.refl with shift := d }

theorem ValRen.shifted_rel {d : Int} {a b : Nat} (h : (ValRen.shifted d).rel a b) : a = b := h

def Renaming.shifted (d : Int) : Renaming := ⟨ValRen.shifted d, PartialBijection.refl⟩

abbrev Renaming.refl : Renaming := Renaming.shifted 0

abbrev Ty.Same (t : Ty) : t.den0 T → t.den0 T → Prop := Ty.rel0 ValRen.refl t

theorem Ty.same_of_deq {t : Ty} (hc : t.comparable T = true) {x y : t.den0 T} (h : t.deq0 x y = true) : Ty.Same t x y :=
  Ty.rel0_deq_right hc (Ty.rel0_refl t hc x) h

namespace Step

section Machine
variable {d e : Ty}

abbrev Instances.Shift (shift : Int) {m : MachineV T d e} : List (Instance m) → List (Instance m) → Prop :=
  Instances.Renaming (ValRen.shifted shift)

abbrev Machines.Shift (shift : Int) {ms : List (MachineV T d e)} : Machines ms → Machines ms → Prop :=
  Machines.Renaming (ValRen.shifted shift)

abbrev Machines.Same {ms : List (MachineV T d e)} : Machines ms → Machines ms → Prop := Machines.Shift 0

end Machine

variable {v : ServiceV T} {d : Int}

def StateShift (d : Int) (s s' : State v) : Prop :=
  Ty.rel0 (ValRen.shifted d) v.data s.data s'.data ∧ Machines.Shift d s.machines s'.machines ∧
    Forall2 (Pending.Rel (Renaming.shifted d)) s.pending s'.pending ∧ (ValRen.shifted d).point .ms s.now s'.now ∧
    s.fresh = s'.fresh ∧ s.nextId = s'.nextId

abbrev StateSame (s s' : State v) : Prop := StateShift 0 s s'

abbrev Outcome.Shift (d : Int) : Outcome T → Outcome T → Prop := Outcome.Renaming (Renaming.shifted d)

abbrev Outcome.Same : Outcome T → Outcome T → Prop := Outcome.Shift 0

def SteppedShift (d : Int) (r r' : Stepped v) : Prop :=
  StateShift d r.state r'.state ∧ Outcome.Shift d r.outcome r'.outcome ∧
    Forall2 (Ty.rel0 (ValRen.shifted d) v.event) r.events r'.events ∧ Forall2 (OutLine.Rel (Renaming.shifted d)) r.out r'.out

abbrev SteppedSame (r r' : Stepped v) : Prop := SteppedShift 0 r r'

abbrev Input.Shift (d now now' : Int) : Input v → Input v → Prop := Input.Renaming (Renaming.shifted d) now now'

abbrev Input.Same (now now' : Int) : Input v → Input v → Prop := Input.Shift 0 now now'

theorem StateShift.ren {s s' : State v} (h : StateShift d s s') : StateRen (Renaming.shifted d) s s' := by
  obtain ⟨hdata, hmach, hpend, hnow, hf, hn⟩ := h
  exact .of ⟨hdata, hmach, hpend, hnow, fun k => show _ = _ by rw [hf], fun k => show _ = _ by rw [hn]⟩

theorem StateRen.shift {s s' : State v} (h : StateRen (Renaming.shifted d) s s') : StateShift d s s' := by
  have hpend := h.pending
  obtain ⟨hdata, hmach, -, hnow, hf, hn⟩ := h
  exact ⟨hdata, hmach, hpend, hnow, hf 0, hn 0⟩

theorem step_shift [Runnable v] (ho : v.Equivariant) {s s' : State v} (hs : StateShift d s s') {x x' : Input v}
    (hx : Input.Shift d s.now s'.now x x') : SteppedShift d (step v s x) (step v s' x') := by
  obtain ⟨hst, hout, hev, hol⟩ := step_ren ho (PartialBijection.mono_of_eq ValRen.shifted_rel) hs.ren hx
  exact ⟨StateRen.shift hst, hout, hev, hol⟩

theorem step_same [Runnable v] (ho : v.Equivariant) {s s' : State v} (hs : StateSame s s') {x x' : Input v}
    (hx : Input.Same s.now s'.now x x') :
    SteppedSame (step v s x) (step v s' x') :=
  step_shift ho hs hx

end Step

end Tazuna.Ir

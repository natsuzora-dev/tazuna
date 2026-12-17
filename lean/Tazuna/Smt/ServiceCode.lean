import Tazuna.Smt.Kept
import Tazuna.Smt.RuleCode

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

structure ServiceCode (L : Layout) (v : ServiceV T) where
  apply : HandlerDef L [Ty.applyContext v.data, v.event] v.data
  invariants : RulesCode L v.data
  invariantsFits : Term .bool

def ServiceCode.of (L : Layout) (v : ServiceV T) (hd : v.data.termCoded = true) (he : v.event.termCoded = true) :
    Except EncodeGap (ServiceCode L v) := do
  let apply ← v.apply.define L (by simp [Ty.applyContext, he]; rfl) hd
  let (inv, ci) ← RuleV.codes L hd v.invariants
  pure ⟨apply, inv, ci⟩

abbrev ServiceCode.fits {L : Layout} {v : ServiceV T} (fin : ServiceCode L v) : Term .bool := andT fin.apply.fits fin.invariantsFits

section
variable {L : Layout} {v : ServiceV T} {hd : v.data.termCoded = true} {he : v.event.termCoded = true}

theorem ServiceCode.of_ok {fin : ServiceCode L v} (h : ServiceCode.of L v hd he = .ok fin) :
    v.apply.code L = .ok (fin.apply.code, fin.apply.fits) ∧ RuleV.codes L hd v.invariants = .ok (fin.invariants, fin.invariantsFits) := by
  obtain ⟨a, h1, h⟩ := bind_ok.1 h
  obtain ⟨⟨n, ci⟩, h2, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  exact ⟨Closure.define_code _ h1, h2⟩

theorem serviceCode_exact {M : SolverModel} {fin : ServiceCode L v} (h : ServiceCode.of L v hd he = .ok fin) :
    Holds M fin.fits ↔ (v.apply.fits L.count).1 ∧ RuleV.fits L.count v.invariants := by
  obtain ⟨h1, h2⟩ := ServiceCode.of_ok h
  rw [holds_andT, (v.apply.code_exact (M := M) h1).1, RuleV.codes_exact h2]

end

end Tazuna.Smt

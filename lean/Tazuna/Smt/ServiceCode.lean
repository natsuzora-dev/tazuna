import Tazuna.Smt.Kept
import Tazuna.Smt.RuleCode

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

structure ServiceCode (L : Layout) (v : ServiceV T) where
  apply : Code L (Ty.fn [Ty.applyContext v.data, v.event] v.data)
  applyFits : Term .bool
  invariants : RulesCode L v.data
  invariantsFits : Term .bool

def ServiceCode.of (L : Layout) (v : ServiceV T) (hd : v.data.termCoded = true) : Except EncodeGap (ServiceCode L v) := do
  let (apply, ca) ← v.apply.code L
  let (inv, ci) ← RuleV.codes L hd v.invariants
  pure ⟨apply, ca, inv, ci⟩

abbrev ServiceCode.fits {L : Layout} {v : ServiceV T} (fin : ServiceCode L v) : Term .bool := andT fin.applyFits fin.invariantsFits

section
variable {L : Layout} {v : ServiceV T} {hd : v.data.termCoded = true}

theorem ServiceCode.of_ok {fin : ServiceCode L v} (h : ServiceCode.of L v hd = .ok fin) :
    v.apply.code L = .ok (fin.apply, fin.applyFits) ∧ RuleV.codes L hd v.invariants = .ok (fin.invariants, fin.invariantsFits) := by
  obtain ⟨⟨a, ca⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨⟨n, ci⟩, h2, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  exact ⟨h1, h2⟩

theorem serviceCode_exact {M : SolverModel} {fin : ServiceCode L v} (h : ServiceCode.of L v hd = .ok fin) :
    Holds M fin.fits ↔ (v.apply.fits L.count).1 ∧ RuleV.fits L.count v.invariants := by
  obtain ⟨h1, h2⟩ := ServiceCode.of_ok h
  rw [holds_andT, (v.apply.code_exact (M := M) h1).1, RuleV.codes_exact h2]

end

end Tazuna.Smt

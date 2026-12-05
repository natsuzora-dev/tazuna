import Tazuna.Smt.Kept
import Tazuna.Smt.EncodeExact

namespace Tazuna.Smt

open Tazuna.Ir

structure ServiceCode (L : Layout) (v : ServiceV) where
  apply : Code L (Ty.fn [Ty.applyContext v.records, v.event] v.records)
  applyFits : Term .bool
  invariants : Code L (Ty.fn [v.records] Ty.rules)
  invariantsFits : Term .bool

def ServiceCode.of (L : Layout) (v : ServiceV) : Except EncodeGap (ServiceCode L v) := do
  let (apply, ca) ← v.apply.code L
  let (inv, ci) ← v.invariants.code L
  pure ⟨apply, ca, inv, ci⟩

abbrev ServiceCode.fits {L : Layout} {v : ServiceV} (fin : ServiceCode L v) : Term .bool := andT fin.applyFits fin.invariantsFits

section
variable {L : Layout} {v : ServiceV}

theorem ServiceCode.of_ok {fin : ServiceCode L v} (h : ServiceCode.of L v = .ok fin) :
    v.apply.code L = .ok (fin.apply, fin.applyFits) ∧ v.invariants.code L = .ok (fin.invariants, fin.invariantsFits) := by
  obtain ⟨⟨a, ca⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨⟨n, ci⟩, h2, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  exact ⟨h1, h2⟩

theorem serviceCode_exact {M : Model} {fin : ServiceCode L v} (h : ServiceCode.of L v = .ok fin) :
    Holds M fin.fits ↔ (v.apply.fits L.count).1 ∧ (v.invariants.fits L.count).1 := by
  obtain ⟨h1, h2⟩ := ServiceCode.of_ok h
  rw [holds_andT, (v.apply.code_exact (M := M) h1).1, (v.invariants.code_exact (M := M) h2).1]

end

end Tazuna.Smt

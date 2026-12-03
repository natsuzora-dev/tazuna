import Tazuna.Smt.Kept
import Tazuna.Smt.EncodeExact

/-! The codes of a service's own functions, which every step kind reads. -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- The codes of the service's functions a step applies, each with its condition: `apply` to each event and
`invariants` at the step's end. A step builds them once and every part of it reads them; a query reads only the
invariants'. -/
structure ServiceCode (L : Layout) (v : ServiceV) where
  apply : Code L (Ty.fn [Ty.applyContext v.records, v.event] v.records)
  applyFits : TTerm .bool
  invariants : Code L (Ty.fn [v.records] Ty.rules)
  invariantsFits : TTerm .bool

/-- The service's codes, from the sources it keeps. -/
def ServiceCode.of (L : Layout) (v : ServiceV) : Except EncodeGap (ServiceCode L v) := do
  let (apply, ca) ← v.apply.code L
  let (inv, ci) ← v.invariants.code L
  pure ⟨apply, ca, inv, ci⟩

/-- Both codes' conditions. -/
abbrev ServiceCode.fits {L : Layout} {v : ServiceV} (fin : ServiceCode L v) : TTerm .bool := andT fin.applyFits fin.invariantsFits

section
variable {L : Layout} {v : ServiceV}

theorem ServiceCode.of_ok {fin : ServiceCode L v} (h : ServiceCode.of L v = .ok fin) :
    v.apply.code L = .ok (fin.apply, fin.applyFits) ∧ v.invariants.code L = .ok (fin.invariants, fin.invariantsFits) := by
  obtain ⟨⟨a, ca⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨⟨n, ci⟩, h2, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  exact ⟨h1, h2⟩

/-- The service's codes' own condition is exact: it holds exactly when `apply` and `invariants` fit. -/
theorem serviceCode_exact {M : Model} {fin : ServiceCode L v} (h : ServiceCode.of L v = .ok fin) :
    Holds M fin.fits ↔ (v.apply.fits L.count).1 ∧ (v.invariants.fits L.count).1 := by
  obtain ⟨h1, h2⟩ := ServiceCode.of_ok h
  rw [holds_andT, (v.apply.code_exact (M := M) h1).1, (v.invariants.code_exact (M := M) h2).1]

end

end Tazuna.Smt

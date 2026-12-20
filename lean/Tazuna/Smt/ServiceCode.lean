import Tazuna.Smt.Kept
import Tazuna.Smt.RuleCode

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

structure ServiceCode (L : Layout) (v : ServiceV T) where
  apply : HandlerDef L [Ty.applyContext v.data, v.event] v.data
  invariants : RulesCode L v.data
  invariantsFits : Tm .bool

def ServiceCode.of (L : Layout) (v : ServiceV T) (hd : v.data.termCoded = true) (he : v.event.termCoded = true) :
    EncM (ServiceCode L v) := do
  let apply ← v.apply.define L (by simp [Ty.applyContext, he]; rfl) hd
  let (inv, ci) ← RuleV.codes L hd v.invariants
  pure ⟨apply, inv, ci⟩

section
variable {L : Layout} {v : ServiceV T}
open TermTable

/-- What the service's handlers built in `X` mean: `apply`'s, and its invariants' with their condition. -/
def ServiceCode.Ok (X : TermTable) (fin : ServiceCode L v) : Prop :=
  fin.apply.Ok X v.apply.toClosure ∧ RulesCode.Ok X v.invariants fin.invariants ∧ fin.invariantsFits.Valid X ∧
    ∀ M, (X.Holds M fin.invariantsFits ↔ RuleV.fits L.count v.invariants)

theorem ServiceCode.Ok.le {X X' : TermTable} {fin : ServiceCode L v} (h : fin.Ok X) (hle : X.Le X') : fin.Ok X' :=
  ⟨h.1.le hle, h.2.1.le hle, h.2.2.1.le hle, fun M => by rw [Holds.le hle h.2.2.1.1]; exact h.2.2.2 M⟩

theorem ServiceCode.of_made (hd : v.data.termCoded = true) (he : v.event.termCoded = true) (st : TermTable) :
    MadeOk st ((ServiceCode.of L v hd he).run st) fun X fin => fin.Ok X := by
  simp only [ServiceCode.of]
  refine MadeOk.bind (v.apply.toClosure.define_made _ _ st) fun a st1 _ ha => ?_
  refine MadeOk.bind (RuleV.codes_made hd v.invariants st1) fun ic st2 h2 hic => ?_
  obtain ⟨inv, ci⟩ := ic
  exact MadeOk.pure fun X hX => ⟨ha X (h2.trans hX), (hic X hX).1, (hic X hX).2.1, (hic X hX).2.2⟩

/-- The service's condition: `apply`'s fitting and its invariants', built from `t`. -/
def ServiceCode.fits {X0 : TermTable} (fin : ServiceCode L v) (h : fin.Ok X0) {t : TermTable} (hX : X0.Le t) :
    Grown t (TmIn · .bool) :=
  G.andT ⟨fin.apply.fits.id, (h.le hX).1.1.2.1⟩ ⟨fin.invariantsFits.id, (h.le hX).2.2.1⟩

/-- The service's condition is exact for `apply`'s fitting and its invariants'. -/
theorem ServiceCode.fits_keeps {X0 : TermTable} {fin : ServiceCode L v} (h : fin.Ok X0) {t : TermTable}
    (hX : X0.Le t) :
    (fin.fits h hX).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔
      (v.apply.fits L.count).1 ∧ RuleV.fits L.count v.invariants) := fun X hX' M => by
  have h'' := h.le (hX.trans ((fin.fits h hX).le.trans hX'))
  unfold ServiceCode.fits at hX' ⊢
  rw [G.andT_holds _ _ X hX' M, TmIn.tm_mk, TmIn.tm_mk, (h''.1.2 M).1, h''.2.2.2 M]

end

end Tazuna.Smt

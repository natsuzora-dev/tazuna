import Tazuna.Smt.Kept
import Tazuna.Smt.RuleCode

namespace Tazuna.Smt

variable {T : Ir.Program}

open Tazuna.Ir BuildE

structure ServiceCode (L : Layout T) (v : ServiceV T) where
  apply : HandlerDef L [Ty.applyContext v.data, v.event] v.data
  invariants : RulesCode L v.data
  invariantsFits : Tm .bool

section
variable {L : Layout T} {v : ServiceV T}
open TermTable

/-- What the service's handlers built in `X` mean: `apply`'s, and its invariants' with their condition. -/
structure ServiceCode.Ok (X : TermTable) (svc : ServiceCode L v) : Prop where
  apply : svc.apply.Ok X v.apply.toClosure
  invariants : RulesCode.Ok X v.invariants svc.invariants
  fits : Decides (RuleV.fits L.count v.invariants) X svc.invariantsFits

theorem ServiceCode.Ok.le {X X' : TermTable} {svc : ServiceCode L v} (h : svc.Ok X) (hle : X.Le X') : svc.Ok X' :=
  ⟨h.apply.le hle, h.invariants.le hle, h.fits.le hle⟩

instance : Stays fun X (c : ServiceCode L v) => c.Ok X := ⟨.le⟩

def ServiceCode.of {t : TermTable} (gs : GlobalTable L t) (v : ServiceV T) (hd : v.data.termCoded = true) (he : v.event.termCoded = true) :
    BuildE t (In fun X (c : ServiceCode L v) => c.Ok X) :=
  bindE (v.apply.define gs (by simp [Ty.applyContext, he]; rfl) hd) fun h0 a => bindE (RuleV.codes (gs.lift h0) hd v.invariants) fun h i =>
  .pure (.ok ⟨⟨a.val, i.val.1, i.val.2⟩, a.valid.le h, i.valid.1, i.valid.2⟩)

/-- The service's condition: `apply`'s fitting and its invariants', built from `t`. -/
def ServiceCode.fits {X0 : TermTable} (svc : ServiceCode L v) (h : svc.Ok X0) {t : TermTable} (hX : X0.Le t) :
    Build t (TmIn · .bool) :=
  G.andT ⟨svc.apply.fits.id, (h.le hX).apply.built.fits⟩ ⟨svc.invariantsFits.id, (h.le hX).fits.1⟩

/-- The service's condition is exact for `apply`'s fitting and its invariants'. -/
theorem ServiceCode.fits_keeps {X0 : TermTable} {svc : ServiceCode L v} (h : svc.Ok X0) {t : TermTable}
    (hX : X0.Le t) :
    (svc.fits h hX).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔
      (v.apply.fits L.count).1 ∧ RuleV.fits L.count v.invariants) := fun X hX' M => by
  have h'' := h.le (hX.trans ((svc.fits h hX).le.trans hX'))
  unfold ServiceCode.fits at hX' ⊢
  rw [G.andT_holds _ _ X hX' M, TmIn.tm_mk, TmIn.tm_mk, (h''.apply.means M).1, h''.fits.2 M]

end

end Tazuna.Smt

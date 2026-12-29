import Tazuna.Smt.Admit

namespace Tazuna.Smt

variable {T : Ir.Program}

open Tazuna.Ir BuildE

structure OwnQueryCode (L : Layout T) {d : Ty} (q : OwnQueryV T d) where
  validates : RulesCode L q.payload
  resolve : HandlerDef L [Ty.ownQueryContext d q.payload] q.result

structure OwnQueryStructureFree {d : Ty} (q : OwnQueryV T d) : Prop where
  data : d.isStructureFree T = true
  payload : q.payload.isStructureFree T = true
  result : q.result.isStructureFree T = true
  context : (Ty.ownQueryContext d q.payload).isStructureFree T = true

theorem _root_.Tazuna.Ir.OwnQueryV.structureFree {d : Ty} (q : OwnQueryV T d) : OwnQueryStructureFree q := by
  have h := q.resolve.ht
  simp only [Side.queryContext, Ty.ownQueryContext] at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp_all [Ty.ownQueryContext]

section
variable {d : Ty} {q : OwnQueryV T d} (hd : OwnQueryStructureFree q)
include hd

theorem OwnQueryStructureFree.contextArgs : (Ty.tuple [Ty.ownQueryContext d q.payload]).isStructureFree T = true := by
  simp [hd.context]

end

/-- What an own query's definitions built in `X` mean: its rules', and its resolution's for its closure. -/
structure OwnQueryCode.Ok (X : TermTable) {L : Layout T} {d : Ty} {q : OwnQueryV T d} (qc : OwnQueryCode L q) : Prop where
  validates : RulesCode.Ok X q.validates qc.validates
  resolve : qc.resolve.Ok X q.resolve.toClosure

theorem OwnQueryCode.Ok.le {X X' : TermTable} {L : Layout T} {d : Ty} {q : OwnQueryV T d}
    {qc : OwnQueryCode L q} (h : qc.Ok X) (hle : X.Le X') : qc.Ok X' :=
  ⟨h.validates.le hle, h.resolve.le hle⟩

/-- The fittings of an own query's handlers. -/
abbrev _root_.Tazuna.Ir.OwnQueryV.fits (S : Ty → Nat) {d : Ty} (q : OwnQueryV T d) : Prop :=
  RuleV.fits S q.validates ∧ (q.resolve.fits S).1

instance {L : Layout T} {d : Ty} {q : OwnQueryV T d} {φ : Prop} : Stays fun X (c : OwnQueryCode L q × Tm .bool) => c.1.Ok X ∧ Decides φ X c.2 :=
  ⟨fun h hle => ⟨h.1.le hle, h.2.le hle⟩⟩

/-- An own query's definitions, each its function, with a condition exact for all their fittings. -/
def OwnQueryCode.of {L : Layout T} {t : TermTable} (gs : GlobalTable L t) {d : Ty} (q : OwnQueryV T d)
    (hq : q.payload.termCoded = true ∧ q.result.termCoded = true) :
    BuildE t (In fun X (c : OwnQueryCode L q × Tm .bool) => c.1.Ok X ∧ Decides (q.fits L.count) X c.2) :=
  bindE (RuleV.codes gs hq.1 q.validates) fun h0 a => bindE (q.resolve.define (gs.lift h0) rfl hq.2) fun h1 x =>
  ofG ((Exact.and ⟨a.val.2, a.valid.2.le h1⟩ (DefIn.fits x)).bind fun h2 c =>
    .pure ⟨(⟨a.val.1, x.val⟩, c.val), ⟨a.valid.1.le (by le_chain), x.valid.le h2⟩, c.valid⟩)

end Tazuna.Smt

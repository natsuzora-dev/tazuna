import Tazuna.Smt.RuleCode

namespace Tazuna.Smt

variable {T : Ir.Program}

open Tazuna.Ir BuildE

structure CommandCode (L : Layout T) {d e : Ty} {s : Side} (x : CommandEntry T d e s) where
  validates : RulesCode L x.payload
  decide : HandlerDef L [s.commandContext d x.payload] (Ty.result (.list e) x.rejection)
  ensures : RulesCode L (s.after d x.payload)

structure CommandStructureFree {d e : Ty} {s : Side} (x : CommandEntry T d e s) : Prop where
  data : d.isStructureFree T = true
  event : e.isStructureFree T = true
  payload : x.payload.isStructureFree T = true
  rejection : x.rejection.isStructureFree T = true
  context : (s.commandContext d x.payload).isStructureFree T = true

theorem _root_.Tazuna.Ir.CommandEntry.structureFree {d e : Ty} {s : Side} (x : CommandEntry T d e s) :
    CommandStructureFree x := by
  have h := x.decide.ht
  cases s <;>
  simp only [Side.commandContext, Ty.commandContext, Ty.ownCommandContext, Ty.result] at h <;>
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp_all [Side.commandContext, Ty.commandContext, Ty.ownCommandContext]

theorem _root_.Tazuna.Ir.CommandEntry.caller_isStructureFree {d e c : Ty} (x : CommandV T d e c) :
    c.isStructureFree T = true := by
  have h := x.structureFree.context
  simp_all [Side.commandContext, Ty.commandContext]

section
variable {d e : Ty} {s : Side} {x : CommandEntry T d e s} (hd : CommandStructureFree x)
include hd

theorem CommandStructureFree.contextArgs : (Ty.tuple [s.commandContext d x.payload]).isStructureFree T = true := by
  simp [hd.context]
theorem CommandStructureFree.result : (Ty.result (.list e) x.rejection).isStructureFree T = true := by
  simp [Ty.result, hd.event, hd.rejection]
theorem CommandStructureFree.after : (s.after d x.payload).isStructureFree T = true := by
  have h := hd.context
  cases s <;> simp_all [Side.after, Side.commandContext, Ty.after, Ty.ownAfter, hd.data]

end

section
variable {L : Layout T}
open TermTable

/-- What a command's handlers built in `X` mean: its validations', its decision's and its ensures'. -/
structure CommandCode.Ok (X : TermTable) {d e : Ty} {s : Side} {x : CommandEntry T d e s} (cc : CommandCode L x) : Prop where
  validates : RulesCode.Ok X x.validates cc.validates
  decide : cc.decide.Ok X x.decide.toClosure
  ensures : RulesCode.Ok X x.ensures cc.ensures

theorem CommandCode.Ok.le {X X' : TermTable} {d e : Ty} {s : Side} {x : CommandEntry T d e s} {cc : CommandCode L x}
    (h : cc.Ok X) (hle : X.Le X') : cc.Ok X' :=
  ⟨h.validates.le hle, h.decide.le hle, h.ensures.le hle⟩

/-- The fittings of a command's handlers. -/
abbrev _root_.Tazuna.Ir.CommandEntry.fits (S : Ty → Nat) {d e : Ty} {s : Side} (x : CommandEntry T d e s) : Prop :=
  RuleV.fits S x.validates ∧ (x.decide.fits S).1 ∧ RuleV.fits S x.ensures

instance {L : Layout T} {d e : Ty} {s : Side} {x : CommandEntry T d e s} {φ : Prop} : Stays fun X (c : CommandCode L x × Tm .bool) => c.1.Ok X ∧ Decides φ X c.2 :=
  ⟨fun h hle => ⟨h.1.le hle, h.2.le hle⟩⟩

/-- A command's handlers, each its function, with a condition exact for all their fittings. -/
def CommandCode.of {L : Layout T} {t : TermTable} (gs : GlobalTable L t) {d e : Ty} {s : Side}
    (x : CommandEntry T d e s) (hp : x.payload.termCoded = true) :
    BuildE t (In fun X (c : CommandCode L x × Tm .bool) => c.1.Ok X ∧ Decides (x.fits L.count) X c.2) :=
  bindE (RuleV.codes gs hp x.validates) fun h0 a => bindE (x.decide.define (gs.lift h0) (by cases s <;> rfl) rfl) fun h1 dx =>
  bindE (RuleV.codes (gs.lift (h0.trans h1)) (by cases s <;> rfl) x.ensures) fun h2 n =>
  ofG (((DefIn.fits (dx.lift h2)).and ⟨n.val.2, n.valid.2⟩).bind fun h3 c =>
    (Exact.and ⟨a.val.2, a.valid.2.le (by le_chain)⟩ c).bind fun h4 c' =>
    .pure ⟨(⟨a.val.1, dx.val, n.val.1⟩, c'.val), ⟨a.valid.1.le (by le_chain), dx.valid.le (by le_chain),
      n.valid.1.le (by le_chain)⟩, c'.valid⟩)

end

end Tazuna.Smt

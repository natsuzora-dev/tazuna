import Tazuna.Smt.RuleCode

namespace Tazuna.Smt

open Tazuna.Ir

structure CommandCode (L : Layout) {r e c : Ty} (x : CommandV r e c) where
  validates : RulesCode L x.payload
  decide : Code L (Ty.fn [Ty.commandContext r c x.payload] (Ty.result (.list e) x.rejection))
  ensures : RulesCode L (Ty.after r c x.payload)

structure CommandStructureFree {r e c : Ty} (x : CommandV r e c) : Prop where
  records : r.isStructureFree = true
  event : e.isStructureFree = true
  caller : c.isStructureFree = true
  payload : x.payload.isStructureFree = true
  rejection : x.rejection.isStructureFree = true

theorem _root_.Tazuna.Ir.CommandV.structureFree {r e c : Ty} (x : CommandV r e c) : CommandStructureFree x := by
  have h := x.decide.ht
  simp only [Ty.commandContext, Ty.origin, Ty.result, Ty.isStructureFree, Ty.isStructureFrees, Ty.isStructureFreess, Ty.isStructureFreeFields, Bool.and_eq_true] at h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp_all

section
variable {r e c : Ty} {x : CommandV r e c} (hd : CommandStructureFree x)
include hd

theorem CommandStructureFree.origin : (Ty.origin c).isStructureFree = true := by
  simp [Ty.origin, Ty.isStructureFree, Ty.isStructureFreess, Ty.isStructureFreeFields, hd.caller]
theorem CommandStructureFree.context : (Ty.commandContext r c x.payload).isStructureFree = true := by
  simp [Ty.commandContext, Ty.origin, Ty.isStructureFree, Ty.isStructureFreess, Ty.isStructureFreeFields, hd.records, hd.payload, hd.caller]
theorem CommandStructureFree.contextArgs : (Ty.tuple [Ty.commandContext r c x.payload]).isStructureFree = true := by
  simp [Ty.isStructureFree, Ty.isStructureFrees, hd.context]
theorem CommandStructureFree.events : (Ty.list e).isStructureFree = true := by simp [Ty.isStructureFree, hd.event]
theorem CommandStructureFree.result : (Ty.result (.list e) x.rejection).isStructureFree = true := by
  simp [Ty.result, Ty.isStructureFree, Ty.isStructureFreess, Ty.isStructureFreeFields, hd.event, hd.rejection]
theorem CommandStructureFree.decide : (Ty.fn [Ty.commandContext r c x.payload] (Ty.result (.list e) x.rejection)).isStructureFree = true := by
  simp only [Ty.isStructureFree, Ty.isStructureFrees, hd.context, hd.result, Bool.and_self]
theorem CommandStructureFree.after : (Ty.after r c x.payload).isStructureFree = true := by
  simp [Ty.after, Ty.commandContext, Ty.origin, Ty.isStructureFree, Ty.isStructureFreess, Ty.isStructureFreeFields, hd.records, hd.payload, hd.caller]

end

structure CommandCode.Rel (M : Model) (L : Layout) {r e c : Ty} {x : CommandV r e c}
    (cc : CommandCode L x) : Prop where
  validates : RulesCode.Rel M L x.validates cc.validates
  decide : Smt.Rel M L _ (Ty.up _ x.structureFree.decide x.decide.fn) cc.decide
  ensures : RulesCode.Rel M L x.ensures cc.ensures

def CommandCode.of (L : Layout) {r e c : Ty} (x : CommandV r e c) : Except EncodeGap (CommandCode L x × Term .bool) := do
  let (a, c1) ← RuleV.codes L x.validates
  let (d, c2) ← x.decide.code L
  let (n, c3) ← RuleV.codes L x.ensures
  pure (⟨a, d, n⟩, andT c1 (andT c2 c3))

theorem CommandCode.rel_of {M : Model} {L : Layout} {r e c : Ty} {x : CommandV r e c}
    {cc : CommandCode L x} {cx : Term .bool} (h : CommandCode.of L x = .ok (cc, cx)) (hc : Holds M cx) : cc.Rel M L := by
  obtain ⟨⟨a, c1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨⟨d, c2⟩, h2, h⟩ := bind_ok.1 h
  obtain ⟨⟨n, c3⟩, h3, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  have hc := (holds_andT _ _).1 hc
  have hc' := (holds_andT _ _).1 hc.2
  exact ⟨RuleV.codes_rel h1 hc.1, x.decide.code_fn h2 hc'.1, RuleV.codes_rel h3 hc'.2⟩

section
variable {M : Model} {L : Layout}

theorem commandCode_exact {r e c : Ty} {x : CommandV r e c} {cc : CommandCode L x} {cx : Term .bool}
    (h : CommandCode.of L x = .ok (cc, cx)) :
    Holds M cx ↔ RuleV.fits L.count x.validates ∧ (x.decide.fits L.count).1 ∧ RuleV.fits L.count x.ensures := by
  obtain ⟨⟨a, c1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨⟨d, c2⟩, h2, h⟩ := bind_ok.1 h
  obtain ⟨⟨n, c3⟩, h3, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  rw [holds_andT, holds_andT, RuleV.codes_exact h1, (x.decide.code_exact (M := M) h2).1, RuleV.codes_exact h3]

end

end Tazuna.Smt

import Tazuna.Smt.RuleCode

namespace Tazuna.Smt

open Tazuna.Ir

structure CommandCode (L : Layout) {d e : Ty} {s : Side} (x : CommandEntry d e s) where
  validates : RulesCode L x.payload
  decide : Code L (Ty.fn [s.commandContext d x.payload] (Ty.result (.list e) x.rejection))
  ensures : RulesCode L (s.after d x.payload)

structure CommandStructureFree {d e : Ty} {s : Side} (x : CommandEntry d e s) : Prop where
  data : d.isStructureFree = true
  event : e.isStructureFree = true
  payload : x.payload.isStructureFree = true
  rejection : x.rejection.isStructureFree = true
  context : (s.commandContext d x.payload).isStructureFree = true

theorem _root_.Tazuna.Ir.CommandEntry.structureFree {d e : Ty} {s : Side} (x : CommandEntry d e s) :
    CommandStructureFree x := by
  have h := x.decide.ht
  cases s <;>
  simp only [Side.commandContext, Ty.commandContext, Ty.ownCommandContext, Ty.result, Ty.isStructureFree,
    Ty.isStructureFrees, Ty.isStructureFreess, Ty.isStructureFreeFields, Bool.and_eq_true] at h <;>
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp_all [Side.commandContext, Ty.commandContext, Ty.ownCommandContext, Ty.isStructureFree,
    Ty.isStructureFreess, Ty.isStructureFreeFields]

/-- An outside command's callers are of a structure-free type: its context holds one. -/
theorem _root_.Tazuna.Ir.CommandEntry.caller_isStructureFree {d e c : Ty} (x : CommandV d e c) :
    c.isStructureFree = true := by
  have h := x.structureFree.context
  simp_all [Side.commandContext, Ty.commandContext, Ty.isStructureFree, Ty.isStructureFreess,
    Ty.isStructureFreeFields]

section
variable {d e : Ty} {s : Side} {x : CommandEntry d e s} (hd : CommandStructureFree x)
include hd

theorem CommandStructureFree.contextArgs : (Ty.tuple [s.commandContext d x.payload]).isStructureFree = true := by
  simp [Ty.isStructureFree, Ty.isStructureFrees, hd.context]
theorem CommandStructureFree.events : (Ty.list e).isStructureFree = true := by simp [Ty.isStructureFree, hd.event]
theorem CommandStructureFree.result : (Ty.result (.list e) x.rejection).isStructureFree = true := by
  simp [Ty.result, Ty.isStructureFree, Ty.isStructureFreess, Ty.isStructureFreeFields, hd.event, hd.rejection]
theorem CommandStructureFree.decide : (Ty.fn [s.commandContext d x.payload] (Ty.result (.list e) x.rejection)).isStructureFree = true := by
  simp only [Ty.isStructureFree, Ty.isStructureFrees, hd.context, hd.result, Bool.and_self]
theorem CommandStructureFree.after : (s.after d x.payload).isStructureFree = true := by
  have h := hd.context
  cases s <;> simp_all [Side.after, Side.commandContext, Ty.after, Ty.ownAfter, Ty.isStructureFree,
    Ty.isStructureFreess, Ty.isStructureFreeFields, hd.data]

end

structure CommandCode.Rel (M : SolverModel) (L : Layout) {d e : Ty} {s : Side} {x : CommandEntry d e s}
    (cc : CommandCode L x) : Prop where
  validates : RulesCode.Rel M L x.validates cc.validates
  decide : Smt.Rel M L _ (Ty.up _ x.structureFree.decide x.decide.fn) cc.decide
  ensures : RulesCode.Rel M L x.ensures cc.ensures

def CommandCode.of (L : Layout) {d e : Ty} {s : Side} (x : CommandEntry d e s) : Except EncodeGap (CommandCode L x × Term .bool) := do
  let (a, c1) ← RuleV.codes L x.validates
  let (dx, c2) ← x.decide.code L
  let (n, c3) ← RuleV.codes L x.ensures
  pure (⟨a, dx, n⟩, andT c1 (andT c2 c3))

theorem CommandCode.rel_of {M : SolverModel} {L : Layout} {d e : Ty} {s : Side} {x : CommandEntry d e s}
    {cc : CommandCode L x} {cx : Term .bool} (h : CommandCode.of L x = .ok (cc, cx)) (hc : Holds M cx) : cc.Rel M L := by
  obtain ⟨⟨a, c1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨⟨dx, c2⟩, h2, h⟩ := bind_ok.1 h
  obtain ⟨⟨n, c3⟩, h3, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  have hc := (holds_andT _ _).1 hc
  have hc' := (holds_andT _ _).1 hc.2
  exact ⟨RuleV.codes_rel h1 hc.1, x.decide.code_fn h2 hc'.1, RuleV.codes_rel h3 hc'.2⟩

section
variable {M : SolverModel} {L : Layout}

theorem commandCode_exact {d e : Ty} {s : Side} {x : CommandEntry d e s} {cc : CommandCode L x} {cx : Term .bool}
    (h : CommandCode.of L x = .ok (cc, cx)) :
    Holds M cx ↔ RuleV.fits L.count x.validates ∧ (x.decide.fits L.count).1 ∧ RuleV.fits L.count x.ensures := by
  obtain ⟨⟨a, c1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨⟨dx, c2⟩, h2, h⟩ := bind_ok.1 h
  obtain ⟨⟨n, c3⟩, h3, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  rw [holds_andT, holds_andT, RuleV.codes_exact h1, (x.decide.code_exact (M := M) h2).1, RuleV.codes_exact h3]

end

end Tazuna.Smt

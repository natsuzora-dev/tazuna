import Tazuna.Smt.RuleCode

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

structure CommandCode (L : Layout) {d e : Ty} {s : Side} (x : CommandEntry T d e s) where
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

def CommandCode.of (L : Layout) {d e : Ty} {s : Side} (x : CommandEntry T d e s) (hp : x.payload.termCoded = true) :
    EncM (CommandCode L x × Tm .bool) := do
  let (a, c1) ← RuleV.codes L hp x.validates
  let dx ← x.decide.define L (by cases s <;> rfl) rfl
  let (n, c3) ← RuleV.codes L (by cases s <;> rfl) x.ensures
  pure (⟨a, dx, n⟩, ← B.andT c1 (← B.andT dx.fits c3))

section
variable {L : Layout}
open TermTable

/-- What a command's handlers built in `X` mean: its validations', its decision's and its ensures'. -/
def CommandCode.Ok (X : TermTable) {d e : Ty} {s : Side} {x : CommandEntry T d e s} (cc : CommandCode L x) : Prop :=
  RulesCode.Ok X x.validates cc.validates ∧ cc.decide.Ok X x.decide.toClosure ∧ RulesCode.Ok X x.ensures cc.ensures

theorem CommandCode.Ok.le {X X' : TermTable} {d e : Ty} {s : Side} {x : CommandEntry T d e s} {cc : CommandCode L x}
    (h : cc.Ok X) (hle : X.Le X') : cc.Ok X' :=
  ⟨h.1.le hle, h.2.1.le hle, h.2.2.le hle⟩

/-- A command's handlers: each means its function, and the condition is exact for all their fittings. -/
theorem CommandCode.of_made {d e : Ty} {s : Side} (x : CommandEntry T d e s) (hp : x.payload.termCoded = true)
    (st : Interning) :
    MadeOk st ((CommandCode.of L x hp).run st) fun X a => a.1.Ok X ∧ a.2.Valid X ∧ ∀ M, (X.Holds M a.2 ↔
      RuleV.fits L.count x.validates ∧ (x.decide.fits L.count).1 ∧ RuleV.fits L.count x.ensures) := by
  simp only [CommandCode.of]
  refine MadeOk.bind (RuleV.codes_made hp x.validates st) fun ac st1 _ hac => ?_
  obtain ⟨a, c1⟩ := ac
  refine MadeOk.bind (x.decide.toClosure.define_made _ _ st1) fun dx st2 h2 hdx => ?_
  refine MadeOk.bind (RuleV.codes_made _ x.ensures st2) fun nc st3 h3 hnc => ?_
  obtain ⟨n, c3⟩ := nc
  have hd3 := hdx _ h3
  have hn3 := hnc _ (Le.refl _)
  refine MadeOk.bind (MadeOk.ofB (B.andT_holds hd3.1.2.1 hn3.2.1)) fun c st4 h4 hc => ?_
  have ha4 := hac _ (h2.trans (h3.trans h4))
  refine MadeOk.bind (MadeOk.ofB (B.andT_holds ha4.2.1 (hc _ (Le.refl _)).1)) fun c' st5 h5 hc' =>
    MadeOk.pure fun X hX => ?_
  have l4X : st4.tab.Le X := h5.trans hX
  have l3X : st3.tab.Le X := h4.trans l4X
  have l2X : st2.tab.Le X := h3.trans l3X
  have l1X : st1.tab.Le X := h2.trans l2X
  refine ⟨⟨(hac X l1X).1, hdx X l2X, (hnc X l3X).1⟩, (hc' X hX).1, fun M => ?_⟩
  rw [(hc' X hX).2 M, (hc X l4X).2 M, (hac X l1X).2.2 M, ((hdx X l2X).2 M).1, (hnc X l3X).2.2 M]

end

end Tazuna.Smt

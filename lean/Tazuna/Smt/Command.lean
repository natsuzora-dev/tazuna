import Tazuna.Smt.EncodeExact

/-! A command's codes and the facts its data types give, which the step's command and an own command's internal step
share. -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- The codes of a command's functions. -/
structure CommandCode (L : Layout) {r e c : Ty} (x : CommandV r e c) where
  accepts : Code L (Ty.fn [x.input] Ty.rules)
  decide : Code L (Ty.fn [Ty.commandContext r c x.input] (Ty.result (.list e) x.rejection))
  ensures : Code L (Ty.fn [Ty.commandContext r c x.input, r] Ty.rules)

/-- A command's types are data, as the `command` built-in demands of its type arguments. -/
structure CommandData {r e c : Ty} (x : CommandV r e c) : Prop where
  records : r.isData = true
  event : e.isData = true
  caller : c.isData = true
  input : x.input.isData = true
  rejection : x.rejection.isData = true

/-- A command's types are data, since its `decide` is. -/
theorem _root_.Tazuna.Ir.CommandV.data {r e c : Ty} (x : CommandV r e c) : CommandData x := by
  have h := x.decide.ht
  simp only [Ty.commandContext, Ty.origin, Ty.result, Ty.isData, Ty.isDatas, Ty.isDatass, Bool.and_eq_true] at h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp_all

section
variable {r e c : Ty} {x : CommandV r e c} (hd : CommandData x)
include hd

theorem CommandData.accepts : (Ty.fn [x.input] Ty.rules).isData = true := by
  simp [Ty.isData, Ty.isDatas, Ty.rules, hd.input]
theorem CommandData.origin : (Ty.origin c).isData = true := by
  simp [Ty.origin, Ty.isData, Ty.isDatas, Ty.isDatass, hd.caller]
theorem CommandData.context : (Ty.commandContext r c x.input).isData = true := by
  simp [Ty.commandContext, Ty.origin, Ty.isData, Ty.isDatas, Ty.isDatass, hd.records, hd.input, hd.caller]
theorem CommandData.contextArgs : (Ty.tuple [Ty.commandContext r c x.input]).isData = true := by
  simp [Ty.isData, Ty.isDatas, hd.context]
theorem CommandData.events : (Ty.list e).isData = true := by simp [Ty.isData, hd.event]
theorem CommandData.result : (Ty.result (.list e) x.rejection).isData = true := by
  simp [Ty.result, Ty.isData, Ty.isDatas, Ty.isDatass, hd.event, hd.rejection]
theorem CommandData.decide : (Ty.fn [Ty.commandContext r c x.input] (Ty.result (.list e) x.rejection)).isData = true := by
  simp only [Ty.isData, Ty.isDatas, hd.context, hd.result, Bool.and_self]
theorem CommandData.ensures : (Ty.fn [Ty.commandContext r c x.input, r] Ty.rules).isData = true := by
  simp [Ty.isData, Ty.isDatas, Ty.rules, hd.context, hd.records]
theorem CommandData.ensArgs : (Ty.tuple [Ty.commandContext r c x.input, r]).isData = true := by
  simp [Ty.isData, Ty.isDatas, hd.context, hd.records]

end

/-- The codes relate to the command's functions in the model. -/
structure CommandCode.Rel (M : Model) (L : Layout) {r e c : Ty} {x : CommandV r e c}
    (cc : CommandCode L x) : Prop where
  accepts : Smt.Rel M L _ (Ty.up _ x.data.accepts x.accepts.fn) cc.accepts
  decide : Smt.Rel M L _ (Ty.up _ x.data.decide x.decide.fn) cc.decide
  ensures : Smt.Rel M L _ (Ty.up _ x.data.ensures x.ensures.fn) cc.ensures

/-- A command's codes, from the sources it keeps, with their condition. -/
def CommandCode.of (L : Layout) {r e c : Ty} (x : CommandV r e c) : Except EncodeGap (CommandCode L x × Term) := do
  let (a, c1) ← x.accepts.code L
  let (d, c2) ← x.decide.code L
  let (n, c3) ← x.ensures.code L
  pure (⟨a, d, n⟩, andTRaw c1 (andTRaw c2 c3))

theorem CommandCode.rel_of {M : Model} {L : Layout} {r e c : Ty} {x : CommandV r e c}
    {cc : CommandCode L x} {cx : Term} (h : CommandCode.of L x = .ok (cc, cx)) (hc : HoldsRaw M cx) : cc.Rel M L := by
  obtain ⟨⟨a, c1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨⟨d, c2⟩, h2, h⟩ := bind_ok.1 h
  obtain ⟨⟨n, c3⟩, h3, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  have hc := (holds_andTRaw _ _).1 hc
  have hc' := (holds_andTRaw _ _).1 hc.2
  exact ⟨x.accepts.code_fn h1 hc.1, x.decide.code_fn h2 hc'.1, x.ensures.code_fn h3 hc'.2⟩

section
variable {M : Model} {L : Layout}

/-- A command's codes' own condition is exact: it holds exactly when its three kept sources fit. -/
theorem commandCode_exact {r e c : Ty} {x : CommandV r e c} {cc : CommandCode L x} {cx : Term}
    (h : CommandCode.of L x = .ok (cc, cx)) :
    HoldsRaw M cx ↔ (x.accepts.fits L.count).1 ∧ (x.decide.fits L.count).1 ∧ (x.ensures.fits L.count).1 := by
  obtain ⟨⟨a, c1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨⟨d, c2⟩, h2, h⟩ := bind_ok.1 h
  obtain ⟨⟨n, c3⟩, h3, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  rw [holds_andTRaw, holds_andTRaw, (x.accepts.code_exact (M := M) h1).1, (x.decide.code_exact (M := M) h2).1,
    (x.ensures.code_exact (M := M) h3).1]

end

end Tazuna.Smt

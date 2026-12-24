import Tazuna.Smt.FaultSound

namespace Tazuna.Smt

variable {T : Ir.Program}

open Tazuna.Ir

section
variable {v : ServiceV T}

variable {M : SolverModel} {L : Layout T} {lf : LayoutFacts v}
    {coded : StateCoded L lf}

theorem decode_inv {X : TermTable} {S : SymState L v} {s : State v} (hS : S.decode X M L lf = some s) : Step.PendingInv s := by
  obtain ⟨tbl, -, htbl⟩ := (decode_state hS).pending
  intro p hp
  replace hp := htbl.mem_iff.2 hp
  obtain ⟨⟨id, x⟩, -, rfl⟩ := List.mem_map.1 hp
  have key : ∀ shs : List (PendingShape T v.declared v.event), shs = shapes v → ∀ y : Ty.alts T (pendingAlts 0 shs),
      AtShapes (shapes v) (pendingOf shs id y) := by
    rintro _ rfl y; exact ⟨y, congrArg (fun n => pendingOf (shapes v) n y) (pendingOf_id (shapes v) id y)⟩
  exact key _ lf.shapes_eq _

theorem ask_soundOf [Runnable v] (chk : Checked v)
    (senv : ServiceEnv L v lf)
    {inp : SymInput lf senv.nT} {a : StepAsk L v lf inp.kind} (ha : stepAsk L v senv chk coded inp = a)
    {q : TypedScript} (hle : a.kind.tab.Le q.asked.tab) {goal : Tm .bool} {ctx : List (Tm .bool)}
    (hq : q.asked.val.context = a.kind.targetsContext ++ ctx ∧ q.asked.val.asserts = [goal])
    (hM : ∀ c ∈ q.asked.val.context ++ q.asked.val.asserts, q.asked.tab.Holds M c)
    {s : State v} (hS : a.S.val.decode a.kind.tab M L lf = some s)
    {hc : v.caller.isStructureFree T = true} {x : Input v} (hx : inp.decode M L hc = some x)
    {X : TermTable} (hX : a.kind.tab.Le X) :
    Step.PendingInv s ∧ Step.invariants s = [] ∧ q.asked.tab.Holds M goal ∧
      a.t.val.out.Rel X M L lf s x (step v s x) := by
  subst ha
  have K := stepAsk_means L v senv chk coded inp (TermTable.Le.refl _)
  obtain ⟨_, _, _, _, case, _, _, _, _, hcx, -, -, -, -, -, hcs, -⟩ := K.contextMeans
  have hA : ∀ c ∈ (stepAsk L v senv chk coded inp).kind.targetsContext,
      (stepAsk L v senv chk coded inp).kind.tab.Holds M c := fun c h =>
    (TermTable.Holds.le hle ((stepAsk L v senv chk coded inp).kind.valid_targetsContext h).1).1
      (hM c (by rw [hq.1]; exact List.mem_append_left _ (List.mem_append_left _ h)))
  have hcaseH : (stepAsk L v senv chk coded inp).t.val.out.Hit (stepAsk L v senv chk coded inp).kind.tab M :=
    (hcs M).1 (hA case (by simp [KindTable.targetsContext, hcx]))
  have hside := hA (stepAsk L v senv chk coded inp).kind.val.side (by simp [KindTable.targetsContext])
  have hcond : (stepAsk L v senv chk coded inp).kind.tab.Holds M (stepAsk L v senv chk coded inp).t.val.cond := by
    rw [← K.condEq]; exact hA (stepAsk L v senv chk coded inp).kind.val.cond (by simp [KindTable.targetsContext])
  obtain ⟨hcodes, hsites⟩ := stepAsk_side rfl hside
  have hR := decode_state hS
  have hinv := decode_inv hS
  have KX := stepAsk_means L v senv chk coded inp hX
  have hv := (stepAsk L v senv chk coded inp).t.valid
  have hRX := StateRel.le hX (stepAsk L v senv chk coded inp).S.valid hR
  have hhit : (stepAsk L v senv chk coded inp).t.val.out.Hit X M := by
    rw [KX.hit M, TermTable.den_le hX M (stepAsk L v senv chk coded inp).S.valid.pending.1]
    exact (K.hit M).1 hcaseH
  exact ⟨hinv, (K.held_iff hS hside).1 (hA (stepAsk L v senv chk coded inp).kind.val.held (by simp [KindTable.targetsContext])),
    hM goal (by rw [hq.2]; simp), ((KX.step M).2.2 s x hc hRX hx ((TermTable.Holds.le hX hv.codes.1).2 hcodes)
      ((TermTable.Holds.le hX hv.sites.1).2 hsites) hhit).2.1 ((TermTable.Holds.le hX hv.cond.1).2 hcond)⟩

theorem cti_sound [Runnable v] (chk : Checked v)
    (senv : ServiceEnv L v lf)
    (inp : SymInput lf senv.nT) {gs : List FaultTarget} {qs : List (Question L v lf senv.nT)}
    (hq : questions L v senv chk coded inp = (gs, qs)) {q : Question L v lf senv.nT} (hmem : q ∈ qs)
    {g : FaultTarget} (hg : q.target = some g) (hM : ∀ a ∈ q.ask.full.script.tree.asserts, Holds M a)
    {s : State v} (hS : (stepAsk L v senv chk coded inp).S.val.decode (stepAsk L v senv chk coded inp).kind.tab M L lf =
      some s)
    {hc : v.caller.isStructureFree T = true} {x : Input v} (hx : inp.decode M L hc = some x) :
    Step.PendingInv s ∧ Step.invariants s = [] ∧
      (stepAsk L v senv chk coded inp).t.val.out.Rel (stepAsk L v senv chk coded inp).kind.tab M L lf s x
        (step v s x) := by
  rcases mem_questions hq hmem with rfl | ⟨j, g', f, hj, rfl⟩
  · cases hg
  have hgj := (List.getElem?_zip_eq_some.1 hj).1
  obtain ⟨hinv, hheld, -, hrel⟩ := ask_soundOf chk senv rfl (q := (stepAsk L v senv chk coded inp).target j)
    (TermTable.Le.refl _) (goal := g'.2) (ctx := [])
    ⟨(List.append_nil _).symm, by show ((stepAsk L v senv chk coded inp).kind.val.goals[j]?.map (·.2)).toList = _; rw [hgj]; rfl⟩
    ((Script.holds_iff _ M).1 hM) hS hx (TermTable.Le.refl _)
  exact ⟨hinv, hheld, hrel⟩

end

end Tazuna.Smt

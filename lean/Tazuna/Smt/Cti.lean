import Tazuna.Smt.FaultSound

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable {v : ServiceV T}

theorem ensuresFn_mem {i o : Ty} {j : Option Ty} : (k : Ensures (fun t => (Γ : List Ty) × StructureFreeSite T Γ t) i o j) →
    (env : (Ty.tuple k.capturedΓ).den0 T) → ∀ f ∈ (k.fn env).get?, ∃ s ∈ k.get?, f.asSite = s.2.any
  | .command, _, _, hf => by cases hf
  | .query ⟨_, _⟩, _, _, hf => by cases hf; exact ⟨_, rfl, rfl⟩

theorem shape_reach {P : List (AnySite T)} (hv : v.Reach P) {sh : PendingShape T v.event}
    (h : sh ∈ shapes v) (id : Nat)
    (fx : Ty.dens T sh.fields) : (RequestV.external (sh.pending id fx).request).Reach P := by
  have hin := shapes_inSites hv h
  have hd := sh.hfields
  simp only [Ty.isStructureFree_tuple, Ty.isStructureFrees_cons, Bool.and_eq_true] at hd
  refine ⟨hin.1, fun f hf => ?_, hd.1⟩
  obtain ⟨s, hs, e⟩ := ensuresFn_mem _ _ f hf
  rw [e]
  exact hin.2 s hs

theorem pendingOf_reach {P : List (AnySite T)} (hv : v.Reach P) : {k : Nat} → (shs : List (PendingShape T v.event)) → (∀ sh ∈ shs, sh ∈ shapes v) →
    (id : Nat) → (x : Ty.alts T (pendingAlts k shs)) → (RequestV.external (pendingOf shs id x).request).Reach P
  | _, sh :: _, h, id, .inl fx => shape_reach hv (h sh (List.mem_cons_self ..)) id fx
  | _, _ :: shs, h, id, .inr y => pendingOf_reach hv shs (fun sh hs => h sh (List.mem_cons_of_mem _ hs)) id y

variable {M : SolverModel} {L : Layout} {P : List (AnySite T)} {lf : LayoutFacts v} {coded : StateCoded L lf}

theorem decode_inv {P : List (AnySite T)} (hv : v.Reach P) {X : TermTable} {S : SymState L v} {s : State v}
    (hS : S.decode X M L lf = some s) : Step.PendingInv P s := by
  obtain ⟨tbl, -, htbl⟩ := (decode_state hS).pending
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · replace hp := htbl.mem_iff.2 hp
    obtain ⟨⟨id, x⟩, -, rfl⟩ := List.mem_map.1 hp
    exact pendingOf_reach hv _ (fun _ h => lf.mem_shapes h) id _
  · replace hp := htbl.mem_iff.2 hp
    obtain ⟨⟨id, x⟩, -, rfl⟩ := List.mem_map.1 hp
    have key : ∀ shs : List (PendingShape T v.event), shs = shapes v → ∀ y : Ty.alts T (pendingAlts 0 shs),
        AtShapes (shapes v) (pendingOf shs id y) := by
      rintro _ rfl y; exact ⟨y, congrArg (fun n => pendingOf (shapes v) n y) (pendingOf_id (shapes v) id y)⟩
    exact key _ lf.shapes_eq _

theorem ask_soundOf [Runnable v] {P : List (AnySite T)} (chk : Checked P v) (senv : ServiceEnv L P v lf)
    {inp : SymInput L v lf senv.nT} {a : StepAsk L v lf inp.stepKind} (ha : stepAsk L P v senv chk coded inp = a)
    {q : TypedScript} (hle : a.kind.tab.Le q.asked.tab) {goal : Tm .bool} {ctx : List (Tm .bool)}
    (hq : q.asked.context = a.kind.targetsContext ++ ctx ∧ q.asked.asserts = [goal])
    (hM : ∀ c ∈ q.asked.context ++ q.asked.asserts, q.asked.tab.Holds M c)
    {s : State v} (hS : a.S.decode a.kind.tab M L lf = some s)
    {hc : v.caller.isStructureFree T = true} {x : Input v} (hx : inp.decode M L hc = some x)
    {X : TermTable} (hX : a.kind.tab.Le X) :
    Step.PendingInv P s ∧ Step.invariants s = [] ∧ q.asked.tab.Holds M goal ∧
      a.t.out.Rel X M L lf s x (step v s x) := by
  subst ha
  have K := stepAsk_means L P v senv chk coded inp (TermTable.Le.refl _)
  obtain ⟨_, _, _, _, case, _, _, _, _, hcx, -, -, -, -, -, hcs, -⟩ := K.contextMeans
  have hA : ∀ c ∈ (stepAsk L P v senv chk coded inp).kind.targetsContext,
      (stepAsk L P v senv chk coded inp).kind.tab.Holds M c := fun c h =>
    (TermTable.Holds.le hle ((stepAsk L P v senv chk coded inp).kind.valid_targetsContext h).1).1
      (hM c (by rw [hq.1]; exact List.mem_append_left _ (List.mem_append_left _ h)))
  have hcaseH : (stepAsk L P v senv chk coded inp).t.out.Hit (stepAsk L P v senv chk coded inp).kind.tab M :=
    (hcs M).1 (hA case (by simp [KindTable.targetsContext, hcx]))
  have hside := hA (stepAsk L P v senv chk coded inp).kind.side (by simp [KindTable.targetsContext])
  have hcond : (stepAsk L P v senv chk coded inp).kind.tab.Holds M (stepAsk L P v senv chk coded inp).t.cond := by
    rw [← K.condEq]; exact hA (stepAsk L P v senv chk coded inp).kind.cond (by simp [KindTable.targetsContext])
  obtain ⟨hcodes, hsites⟩ := stepAsk_side rfl hside
  have hR := decode_state hS
  have hinv := decode_inv chk.reach hS
  have KX := stepAsk_means L P v senv chk coded inp hX
  have hRX := StateRel.le hX K.vars.1 hR
  have hcv : (stepAsk L P v senv chk coded inp).t.cond.Valid (stepAsk L P v senv chk coded inp).kind.tab :=
    K.condEq ▸ (stepAsk L P v senv chk coded inp).kind.valid_cond
  have hhit : (stepAsk L P v senv chk coded inp).t.out.Hit X M := by
    rw [KX.hit M, TermTable.den_le hX M K.vars.1.2.2.2.2.1.1]
    exact (K.hit M).1 hcaseH
  exact ⟨hinv, (K.held_iff hS hside).1 (hA (stepAsk L P v senv chk coded inp).kind.held (by simp [KindTable.targetsContext])),
    hM goal (by rw [hq.2]; simp), ((KX.step M).2.2 s x hc hRX hinv hx ((TermTable.Holds.le hX K.out.2.1.1).2 hcodes)
      ((TermTable.Holds.le hX K.out.2.2.1).2 hsites) hhit).2.1 ((TermTable.Holds.le hX hcv.1).2 hcond)⟩

theorem cti_sound [Runnable v] {P : List (AnySite T)} (chk : Checked P v) (senv : ServiceEnv L P v lf)
    (inp : SymInput L v lf senv.nT) {gs : List FaultTarget} {qs : List (Question L v lf senv.nT)}
    (hq : questions L P v senv chk coded inp = (gs, qs)) {q : Question L v lf senv.nT} (hmem : q ∈ qs)
    {g : FaultTarget} (hg : q.target = some g) (hM : ∀ a ∈ q.ask.script.tree.asserts, Holds M a)
    {s : State v} (hS : (stepAsk L P v senv chk coded inp).S.decode (stepAsk L P v senv chk coded inp).kind.tab M L lf =
      some s)
    {hc : v.caller.isStructureFree T = true} {x : Input v} (hx : inp.decode M L hc = some x) :
    Step.PendingInv P s ∧ Step.invariants s = [] ∧
      (stepAsk L P v senv chk coded inp).t.out.Rel (stepAsk L P v senv chk coded inp).kind.tab M L lf s x
        (step v s x) := by
  rcases mem_questions hq hmem with rfl | ⟨j, g', f, hj, rfl⟩
  · cases hg
  have hgoal : ∃ gj, (stepAsk L P v senv chk coded inp).kind.goals[j]? = some gj := by
    have hlen := forall2_length (stepAsk_means L P v senv chk coded inp (TermTable.Le.refl _)).goalsMean
    have hj' := (List.getElem?_eq_some_iff.1 hj).1
    simp only [List.length_zip] at hj'
    exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨gj, hgj⟩ := hgoal
  obtain ⟨hinv, hheld, -, hrel⟩ := ask_soundOf chk senv rfl (q := (stepAsk L P v senv chk coded inp).target j)
    (TermTable.Le.refl _) (goal := gj) (ctx := [])
    ⟨(List.append_nil _).symm, by show (stepAsk L P v senv chk coded inp).kind.goals[j]?.toList = _; rw [hgj]; rfl⟩
    ((Script.holds_iff _ ((stepAsk L P v senv chk coded inp).target j).asked.valid M).1 hM) hS hx (TermTable.Le.refl _)
  exact ⟨hinv, hheld, hrel⟩

end

end Tazuna.Smt

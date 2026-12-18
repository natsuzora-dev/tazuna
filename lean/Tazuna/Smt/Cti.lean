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

theorem decode_inv {P : List (AnySite T)} (hv : v.Reach P) {s : State v} (hS : (SymState.vars (L := L) (v := v) 0).decode M L lf = some s) :
    Step.PendingInv P s := by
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
    {inp : SymInput L v lf senv.nT} {a : StepAsk L v lf inp.stepKind} (ha : stepAsk L P v senv coded inp = a)
    {goal : Term .bool} {q : TypedScript}
    (hq : q.context = a.context ++ [a.side, a.held, a.cond] ∧ q.asserts = [goal.strip])
    (hM : ∀ c ∈ q.tree.asserts, Holds M c)
    {s : State v} (hS : (SymState.vars (L := L) (v := v) 0).decode M L lf = some s)
    {hc : v.caller.isStructureFree T = true} {x : Input v} (hx : inp.decode M L hc = some x) :
    Step.PendingInv P s ∧ Step.invariants s = [] ∧ Holds M goal ∧ a.t.out.Rel M L lf s x (step v s x) := by
  have ok := stepAsk_ok ha
  obtain ⟨_, -, hcx⟩ := ok.context
  have hA := fun c (h : c ∈ a.context ++ [a.side, a.held, a.cond, goal.strip]) =>
    hM c (by simpa [TypedScript.tree, hq.1, hq.2] using h)
  have hcaseH : Holds M a.t.out.case := (holds_strip M _).1 (hA _ (by simp [hcx]))
  have hside : Holds M a.side := hA a.side (by simp)
  have hcond : Holds M a.t.cond := (ok.cond M).1 (hA a.cond (by simp))
  obtain ⟨hcodes, hsites⟩ := stepAsk_side ha hside
  have hR := decode_state hS
  have hinv := decode_inv chk.reach hS
  exact ⟨hinv, (ok.held_iff chk hS hside).1 (hA a.held (by simp)), (holds_strip M _).1 (hA _ (by simp)),
    ((step_encode chk senv hR hinv hx ok.step).2 hcodes hsites hcaseH).2.1 hcond⟩

theorem ask_sound [Runnable v] {P : List (AnySite T)} (chk : Checked P v) (senv : ServiceEnv L P v lf)
    {inp : SymInput L v lf senv.nT} {a : StepAsk L v lf inp.stepKind} (ha : stepAsk L P v senv coded inp = a) {goal : Term .bool}
    (hM : ∀ c ∈ (a.ask goal).tree.asserts, Holds M c)
    {s : State v} (hS : (SymState.vars (L := L) (v := v) 0).decode M L lf = some s)
    {hc : v.caller.isStructureFree T = true} {x : Input v} (hx : inp.decode M L hc = some x) :
    Step.PendingInv P s ∧ Step.invariants s = [] ∧ Holds M goal ∧ a.t.out.Rel M L lf s x (step v s x) :=
  ask_soundOf chk senv ha (a.ask_trees goal) hM hS hx

theorem cti_sound [Runnable v] {P : List (AnySite T)} (chk : Checked P v) (senv : ServiceEnv L P v lf)
    (inp : SymInput L v lf senv.nT) {gs : List FaultTarget} {qs : List (Question L v lf senv.nT)}
    (hq : questions L P v senv coded inp = (gs, qs)) {q : Question L v lf senv.nT} (hmem : q ∈ qs)
    {g : FaultTarget} (hg : q.target = some g) (hM : ∀ a ∈ q.tree.asserts, Holds M a)
    {s : State v} (hS : (SymState.vars (L := L) (v := v) 0).decode M L lf = some s)
    {hc : v.caller.isStructureFree T = true} {x : Input v} (hx : inp.decode M L hc = some x) :
    Step.PendingInv P s ∧ Step.invariants s = [] ∧
      (encodeStep L P v senv (SymState.vars (L := L) 0) inp).out.Rel M L lf s x (step v s x) := by
  rcases mem_questions hq hmem with rfl | ⟨j, hj, rfl⟩
  · cases hg
  have ok := stepAsk_ok (L := L) (P := P) (v := v) (senv := senv) (coded := coded) (inp := inp) rfl
  obtain ⟨hinv, hheld, -, hrel⟩ := ask_soundOf chk senv rfl
    ⟨((stepAsk L P v senv coded inp).target_trees j).1, by
      rw [((stepAsk L P v senv coded inp).target_trees j).2, ok.goal hj]; rfl⟩ hM hS hx
  exact ⟨hinv, hheld, hrel⟩

end

end Tazuna.Smt

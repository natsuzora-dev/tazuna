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

variable {M : SolverModel} {L : Layout} {P : List (AnySite T)} {coded : StateCoded L v}

theorem decode_inv {lf : LayoutFacts v} {P : List (AnySite T)} (hv : v.Reach P) {s : State v} (hS : (SymState.vars (L := L) (v := v) 0).decode M L lf = some s) :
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

theorem ask_sound {lf : LayoutFacts v} [Runnable v] {P : List (AnySite T)} (chk : Checked P v) (senv : ServiceEnv L P v lf)
    {inp : SymInput L v lf senv.nT} {a : StepAsk L v lf inp.stepKind} (ha : stepAsk L P v senv coded inp = .ok a) {goal : Term .bool}
    (hM : ∀ c ∈ (a.ask goal).script.asserts, Holds M c)
    {s : State v} (hS : (SymState.vars (L := L) (v := v) 0).decode M L lf = some s)
    {hc : v.caller.isStructureFree T = true} {x : Input v} (hx : inp.decode M L hc = some x) :
    Step.PendingInv P s ∧ Step.invariants s = [] ∧ Holds M goal ∧ a.t.out.Rel M L lf s x (step v s x) := by
  have ok := stepAsk_ok ha
  obtain ⟨_, _, -, -, hcx⟩ := ok.context
  have hA := fun c (h : c ∈ a.base.context ++ [a.side, a.held, a.t.cond, goal]) =>
    hM c (by simpa [TypedScript.script, StepAsk.ask, StepAsk.script] using h)
  have hcaseH : Holds M a.t.out.case := hA a.t.out.case (by simp [hcx])
  have hside : Holds M a.side := hA a.side (by simp)
  have hcond : Holds M a.t.cond := hA a.t.cond (by simp)
  obtain ⟨hcodes, hsites⟩ := stepAsk_side ha hside
  have hR := decode_state hS
  have hinv := decode_inv chk.reach hS
  exact ⟨hinv, (ok.held_iff chk hS hside).1 (hA a.held (by simp)), hA goal (by simp),
    ((step_encode chk senv hR hinv hx ok.step).2 hcodes hsites hcaseH).2.1 hcond⟩

theorem cti_sound {lf : LayoutFacts v} [Runnable v] {P : List (AnySite T)} (chk : Checked P v) (senv : ServiceEnv L P v lf)
    (inp : SymInput L v lf senv.nT) {gs : List FaultTarget} {qs : List (Question L v lf senv.nT)}
    (hq : questions L P v senv coded inp = .ok (gs, qs)) {q : Question L v lf senv.nT} (hmem : q ∈ qs)
    {g : FaultTarget} (hg : q.target = some g) (hM : ∀ a ∈ q.script.asserts, Holds M a)
    {s : State v} (hS : (SymState.vars (L := L) (v := v) 0).decode M L lf = some s)
    {hc : v.caller.isStructureFree T = true} {x : Input v} (hx : inp.decode M L hc = some x) :
    Step.PendingInv P s ∧ Step.invariants s = [] ∧
      ∀ t, encodeStep L P v senv (SymState.vars (L := L) 0) inp = .ok t → t.out.Rel M L lf s x (step v s x) := by
  simp only [questions] at hq
  obtain ⟨a, ha, hq⟩ := bind_ok.1 hq
  cases pure_ok.1 hq
  rcases List.mem_cons.1 hmem with rfl | hmem
  · cases hg
  obtain ⟨g', -, rfl⟩ := List.mem_map.1 hmem
  obtain ⟨hinv, hheld, -, hrel⟩ := ask_sound chk senv ha hM hS hx
  refine ⟨hinv, hheld, fun t ht => ?_⟩
  rw [(stepAsk_ok ha).step] at ht
  cases ht
  exact hrel

end

end Tazuna.Smt

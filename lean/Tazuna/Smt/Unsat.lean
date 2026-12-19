import Tazuna.Smt.Prove
import Tazuna.Semantics.After
import Tazuna.Smt.StrCodeThm
import Tazuna.Smt.Sent

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

/-- The tree `c` holds in the model `M`: what a script's assertion means. -/
def Holds (M : SolverModel) (c : Term .bool) : Prop := (c.denote M).toBool = true

def RequestSorted (L : Layout) (T : TypeTable) (e : Ty) (w : Val) : Prop :=
  ∃ d n k vals, L.find? (.dsl .request [e]) = some (d, n) ∧ w = .ctor d k vals ∧
    ((∃ fs, (L.requestFields e)[k]? = some fs ∧ SortedVs L T fs vals) ∨ (L.requestFields e = [] ∧ k = 0 ∧ vals = []))

def VarSorted (L : Layout) (T : TypeTable) : Ty → Val → Prop
  | .dsl .request [e], w => RequestSorted L T e w
  | t, w => Sorted L T t w

theorem varSorted_of_sorted {L : Layout} {t : Ty} {w : Val} (h : Sorted L T t w) : VarSorted L T t w := by
  unfold VarSorted
  split
  · simp [Sorted] at h
  · exact h

def LayoutSorted (L : Layout) (T : TypeTable) (tys : List Ty) (M : SolverModel) : Prop :=
  ∀ dts vars, L.datatypes? T = some dts → tys.mapM L.sort? = some vars → WellSorted dts vars M

def SortsInhabited (L : Layout) (T : TypeTable) (tys : List Ty) : Prop :=
  ∃ M : SolverModel, (∀ n (h : n < tys.length), VarSorted L T tys[n] (M.vars n)) ∧ LayoutSorted L T tys M

def VarsSorted (L : Layout) (T : TypeTable) (q : TypedScript) (M : SolverModel) : Prop :=
  ∀ n (h : n < q.tys.length), VarSorted L T q.tys[n] (M.vars n)

def AbstractSorted (L : Layout) (T : TypeTable) (q : TypedScript) (M : SolverModel) : Prop :=
  ∃ M₀ c, VarsSorted L T q M₀ ∧
    (∀ n σ, q.tree.vars[n]? = some σ → n < q.tys.length → M.vars n = scodeV q.tree.datatypes c σ (M₀.vars n)) ∧
    ∀ n, q.tree.vars.length ≤ n → ∃ i, M.vars n = .int i

/-- No model where `P` holds and the sorts are kept satisfies the script's definitions and all its assertions: what
an unsat answer for the script's text says. -/
def NoModel (s : Script) (P : SolverModel → Prop) : Prop :=
  ∀ M : SolverModel, P M → WellSorted s.datatypes s.vars M → s.plan.Sat M → ∃ a ∈ s.meaning, ¬ Holds M a

theorem NoModel.none {s : Script} {P : SolverModel → Prop} (h : NoModel s P) (M : SolverModel)
    (hP : ∀ f g l, P { M with defs := f, calls := g, lets := l }) (hS : WellSorted s.datatypes s.vars M) :
    ∃ a ∈ s.meaning, ¬ Holds M a := by
  obtain ⟨f, g, l, hf⟩ := s.plan_conservative M
  obtain ⟨a, ha, hna⟩ := h _ (hP f g l) hS hf
  exact ⟨a, ha, fun hh => hna (by simpa [Holds, Term.denote_fields M f g l a] using hh)⟩

/-- `NoModel` of a script that holds a tree script, read over its trees. -/
theorem NoModel.none_trees {V : Script} {t : TreeScript} (hV : V.HasTrees t) {P : SolverModel → Prop}
    (h : NoModel V P) (M : SolverModel) (hP : ∀ f g l, P { M with defs := f, calls := g, lets := l })
    (hS : WellSorted t.datatypes t.vars M) : ∃ a ∈ t.asserts, ¬ Holds M a := by
  obtain ⟨a, ha, hna⟩ := h.none M hP (by rw [hV.datatypes, hV.vars]; exact hS)
  rw [hV.meaning] at ha
  exact ⟨a, ha, hna⟩

/-- The question's script holds what it asks. -/
theorem TypedScript.script_hasTrees (q : TypedScript) : q.script.HasTrees q.tree where
  datatypes := rfl
  vars := rfl
  abstract := rfl
  shows := rfl
  lt x hx := (q.asked.valid x hx).1
  asserts := by
    simp only [TypedScript.script, TypedScript.tree, TypedScript.context, TypedScript.asserts, ← List.map_append,
      List.map_map]
    exact List.map_congr_left fun x hx => TermTable.unfold_tree (q.asked.valid x hx)

/-- Z3's unsat answer to a question: no model of the question's script, or of a script that holds an abstract variant
of it. -/
structure Unsat (L : Layout) (T : TypeTable) (q : TypedScript) : Prop where
  sorts : SortsInhabited L T q.tys
  answered : NoModel q.script (VarsSorted L T q) ∨
    ∃ lits s, ∃ V : Script, q.tree.absWith lits = some s ∧ V.HasTrees s ∧ NoModel V (AbstractSorted L T q)

/-- A question's goals asked after a prefix that holds its context print the question's text. -/
theorem TypedScript.exact_text (q : TypedScript) {S : Script} (hS : S.HasTrees { q.tree with asserts := q.context })
    (header lits : List String) (g : Goals S.tab) (hg : g.ids.map (g.tab.unfold ·.id) = q.asserts.map (⟨.bool, ·⟩)) :
    ((S.sentPrefix header lits).exactAsk g).text () = q.script.text header := by
  rw [Script.exact_text _ hS.lt]
  refine Script.text_of_trees (s₁ := { S with tab := g.tab, asserts := S.asserts ++ g.ids }) (s₂ := q.script) ?_
    (fun x hx => (q.asked.valid x hx).1) ?_ hS.datatypes hS.vars hS.abstract hS.shows header
  · simp only [List.mem_append]
    rintro x (hx | hx)
    · exact g.le.lt (hS.lt x hx)
    · exact g.lt x hx
  · show (S.asserts ++ g.ids).map (g.tab.unfold ·.id) = (q.asked.context ++ q.asked.asserts).map (q.asked.tab.unfold ·.id)
    rw [List.map_append, List.map_append, hg, q.asserts_unfold,
      List.map_congr_left fun x hx => TermTable.unfold_le g.le (hS.lt x hx), hS.asserts]
    exact congrArg (· ++ _) q.contextScript_hasTrees.asserts.symm

/-- A question's goals asked after the abstract variant of a prefix that holds its context print the text of a script
that holds the question's abstract variant. -/
theorem TypedScript.abs_text {q : TypedScript} {S : Script} (hS : S.HasTrees { q.tree with asserts := q.context })
    {header lits : List String} {g : Goals S.tab} (hg : g.ids.map (g.tab.unfold ·.id) = q.asserts.map (⟨.bool, ·⟩))
    {a : AbstractPrefix (S.sentPrefix header lits).exact.get.1} {k : Keyed}
    (h : (S.sentPrefix header lits).absAsk g = some (a, k)) :
    ∃ s, ∃ V : Script, q.tree.absWith lits = some s ∧ V.HasTrees s ∧ k.text () = V.text header :=
  Script.abs_text hS hg h

/-- What a request sends: its question's goals after a prefix that holds the question's context. -/
theorem Request.sent (r : Request) : ∃ (S : Script) (lits : List String) (g : Goals S.tab),
    S.HasTrees { r.script.tree with asserts := r.script.context } ∧
      g.ids.map (g.tab.unfold ·.id) = r.script.asserts.map (⟨.bool, ·⟩) ∧ r.prefixed = ⟨S.sentPrefix r.header lits, g⟩ := by
  have own (s : TypedScript) (header : List String) : ∃ (S : Script) (lits : List String) (g : Goals S.tab),
      S.HasTrees { s.tree with asserts := s.context } ∧ g.ids.map (g.tab.unfold ·.id) = s.asserts.map (⟨.bool, ·⟩) ∧
        s.prefixed header = ⟨S.sentPrefix header lits, g⟩ :=
    ⟨_, _, s.goals, s.contextScript_hasTrees, s.asserts_unfold, Script.sharedPrefix_ask _ _ _⟩
  rcases r with ⟨q, header, ⟨_, rfl⟩, r⟩ | ⟨s, header⟩
  · cases r with
    | bound => exact own q.bound header
    | target j =>
      exact ⟨_, _, (q.target j).goals, (q.target j).contextScript_hasTrees, (q.target j).asserts_unfold,
        Script.sharedPrefix_ask _ _ _⟩
    | breaks g =>
      refine ⟨_, ?lits, q.anyGoals (q.goalsOf_goals g), q.targets_hasTrees (q.goalsOf_goals g),
        (q.askAny (q.goalsOf_goals g)).asserts_unfold, ?_⟩
      rotate_left
      exact Script.sharedPrefix_ask (q.kind.targetsScript q.datatypes q.tys q.vars) header _
    | breaksAny =>
      refine ⟨_, ?anyLits, q.anyGoals fun _ h => h, q.targets_hasTrees fun _ h => h,
        (q.askAny fun _ h => h).asserts_unfold, ?_⟩
      rotate_left
      exact Script.sharedPrefix_ask (q.kind.targetsScript q.datatypes q.tys q.vars) header _
  · exact own s header

/-- A request sends its question's text. -/
theorem Request.exact_text (r : Request) :
    (r.prefixed.pre.exactAsk r.prefixed.goals).text () = r.script.script.text r.header := by
  obtain ⟨S, lits, g, hS, hg, he⟩ := r.sent
  rw [he]
  exact r.script.exact_text hS r.header lits g hg

/-- A request's abstract variant, where it sends one, is the text of a script that holds its question's abstract
variant. -/
theorem Request.abs_text (r : Request) {a : AbstractPrefix r.prefixed.pre.exact.get.1} {k : Keyed}
    (h : r.prefixed.pre.absAsk r.prefixed.goals = some (a, k)) :
    ∃ lits s, ∃ V : Script, r.script.tree.absWith lits = some s ∧ V.HasTrees s ∧ k.text () = V.text r.header := by
  obtain ⟨S, lits, g, hS, hg, he⟩ := r.sent
  revert a h
  rw [he]
  intro a h
  exact ⟨lits, TypedScript.abs_text hS hg h⟩

theorem Unsat.noModel {L : Layout} {q : TypedScript} (h : Unsat L T q) (M : SolverModel)
    (hM : ∀ n (h : n < q.tys.length), VarSorted L T q.tys[n] (M.vars n)) (hS : WellSorted q.datatypes q.vars M) :
    ∃ a ∈ q.tree.asserts, ¬ Holds M a := by
  refine Classical.byContradiction fun hno => ?_
  have hall : ∀ a ∈ q.tree.asserts, Holds M a := fun a ha => Classical.byContradiction fun hna => hno ⟨a, ha, hna⟩
  rcases h.answered with hn | ⟨_, s, V, hs, hV, hn⟩
  · obtain ⟨a, ha, hna⟩ := NoModel.none_trees q.script_hasTrees hn M (fun _ _ _ => hM) hS
    exact hna (hall a ha)
  · obtain ⟨M₂, c, hv, hi, hS₂, hall₂⟩ := abs_model hs M hall hS
    obtain ⟨a, ha, hna⟩ := NoModel.none_trees hV hn M₂ (fun _ _ _ => ⟨M, c, hM, fun n σ hn _ => hv n σ hn, hi⟩) hS₂
    exact hna (hall₂ a ha)

theorem Unsat.noModel_at {L : Layout} {q : TypedScript} (h : Unsat L T q) {tys : List Ty} (ht : q.tys = tys)
    (hd : L.datatypes? T = some q.datatypes) (hv : q.tys.mapM L.sort? = some q.vars) (M : SolverModel)
    (hM : ∀ n (h : n < tys.length), VarSorted L T tys[n] (M.vars n)) (hS : LayoutSorted L T tys M) :
    ∃ a ∈ q.tree.asserts, ¬ Holds M a := by
  subst ht; exact h.noModel M hM (hS _ _ hd hv)

section
variable {X : TermTable} {M : SolverModel}

theorem mem_brokenIn {rules : List (String × Tm .bool)} {n : String} (h : n ∈ brokenIn X M rules) :
    ∃ rule ∈ rules, ¬ X.Holds M rule.2 ∧ rule.1 = n := by
  simp only [brokenIn, List.mem_filterMap] at h
  obtain ⟨⟨a, b⟩, hm, h⟩ := h
  split at h
  · cases h
  · rename_i hb
    cases h
    exact ⟨(a, b), hm, by simpa [TermTable.Holds] using hb, rfl⟩

theorem mem_ruleNames {rules : List (String × Tm .bool)} {rule : String × Tm .bool} (hm : rule ∈ rules) :
    rule.1 ∈ ruleNames rules :=
  (mem_dedupBy (fun _ _ => beq_iff_eq) _ _).2 (List.mem_map_of_mem hm)

theorem mem_instBroken {cs : InstanceChecks} {n : String} (h : n ∈ instBroken X M cs) :
    ∃ c ∈ cs.slots, X.Holds M c.occupied ∧ n ∈ brokenIn X M c.rules := by
  simp only [instBroken, List.mem_flatMap, List.mem_mergeSort, List.mem_filter] at h
  obtain ⟨c, ⟨hc, ho⟩, hn⟩ := h
  exact ⟨c, hc, ho, hn⟩

end

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} {senv : ServiceEnv L P v lf}

/-- A question about a target whose goal folds to `false` has an assertion no model satisfies. -/
theorem questions_goalFalse [Runnable v] {chk : Checked P v} {coded : StateCoded L lf} {inp : SymInput L v lf senv.nT}
    {gs : List FaultTarget} {qs : List (Question L v lf senv.nT)}
    (hq : questions L P v senv chk coded inp = (gs, qs)) :
    ∀ q ∈ qs, q.goalFalse = true → ∀ M, ∃ a ∈ q.tree.asserts, ¬ Holds M a := by
  intro q hq' hd M
  rcases mem_questions hq hq' with rfl | ⟨j, g, f, hj, rfl⟩
  · cases hd
  · have K := (stepAsk L P v senv chk coded inp).kind
    rw [List.getElem?_zip_eq_some] at hj
    obtain ⟨-, hf⟩ := hj
    rw [TermTable.falses_eq, List.getElem?_map, Option.map_eq_some_iff] at hf
    obtain ⟨x, hx, rfl⟩ := hf
    refine ⟨(stepAsk L P v senv chk coded inp).kind.tab.tree x, ?_, fun h => ?_⟩
    · simp only [Question.tree, TypedScript.tree, List.mem_append, ((stepAsk L P v senv chk coded inp).target_trees j).2,
        hx, Option.map_some, Option.toList_some, List.mem_singleton, or_true]
    · exact TermTable.not_holds_of_folds hd M
        ((TermTable.holds_tree ((stepAsk L P v senv chk coded inp).kind.valid_goal (List.mem_of_getElem? hx)) M).1 h)

end

end Tazuna.Smt

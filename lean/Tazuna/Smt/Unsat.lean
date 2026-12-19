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
  lt x hx := (q.asked.get.valid x hx).1
  asserts := by
    simp only [TypedScript.script, TypedScript.tree, TypedScript.context, TypedScript.asserts, ← List.map_append,
      List.map_map]
    exact List.map_congr_left fun x hx => TermTable.unfold_tree (q.asked.get.valid x hx)

/-- Z3's unsat answer to a question: no model of the question's script, or of a script that holds an abstract variant
of it. -/
structure Unsat (L : Layout) (T : TypeTable) (q : TypedScript) : Prop where
  sorts : SortsInhabited L T q.tys
  answered : NoModel q.script (VarsSorted L T q) ∨
    ∃ lits s, ∃ V : Script, q.tree.absWith lits = some s ∧ V.HasTrees s ∧ NoModel V (AbstractSorted L T q)

/-- A question's goals asked after its context print the question's text. -/
theorem TypedScript.exact_text (q : TypedScript) (header lits : List String)
    (g : Goals (q.contextScript.sentPrefix header lits).exact.get.script.tab)
    (hg : g.ids.map (g.tab.unfold ·.id) = q.asked.get.asserts.map (q.asked.get.tab.unfold ·.id)) :
    ((q.contextScript.sentPrefix header lits).exactAsk g).text () = q.script.text header := by
  have hc : ∀ x ∈ q.contextScript.asserts, x.id < q.contextScript.tab.size :=
    fun x hx => (q.asked.get.valid x (List.mem_append_left _ hx)).1
  have hle : q.contextScript.tab.Le g.tab := by
    have h := g.le
    simp only [Script.sentPrefix, SentPrefix.of, Thunk.get, Script.written_script] at h
    exact h
  rw [Script.exact_text _ hc]
  refine Script.text_of_trees (s₁ := { q.contextScript with tab := g.tab, asserts := q.contextScript.asserts ++ g.ids })
    (s₂ := q.script) ?_ (fun x hx => (q.asked.get.valid x hx).1) ?_ rfl rfl rfl rfl header
  · simp only [List.mem_append]
    rintro x (hx | hx)
    · exact hle.lt (hc x hx)
    · exact g.lt x hx
  · simp only [Script.trees, TypedScript.script, List.map_append, hg]
    congr 1
    exact List.map_congr_left fun x hx => TermTable.unfold_le hle (hc x hx)

/-- A question sent on its own is sent after its context, with its whole script's literals, and with its own goals:
`TypedScript.exact_text` and `TypedScript.abs_text` give its texts. -/
theorem TypedScript.prefixed_sent (q : TypedScript) (header : List String) (i : Fin 1) :
    ∃ lits, ((q.contextScript.sharedPrefix header 1 (fun _ => q.asked.get.asserts) fun _ => q.asserts_lt).sentFor i).1 =
        q.contextScript.sentPrefix header lits ∧
      ((q.contextScript.sharedPrefix header 1 (fun _ => q.asked.get.asserts) fun _ => q.asserts_lt).sentFor i).2.tab =
        q.asked.get.tab ∧
      ((q.contextScript.sharedPrefix header 1 (fun _ => q.asked.get.asserts) fun _ => q.asserts_lt).sentFor i).2.ids =
        q.asked.get.asserts :=
  have h := Script.sentFor_eq q.contextScript header 1 _ (fun _ => q.asserts_lt) i
  ⟨_, h.1, h.2.1, h.2.2⟩

theorem TypedScript.abs_text {q : TypedScript} {header lits : List String}
    {g : Goals (q.contextScript.sentPrefix header lits).exact.get.script.tab}
    (hg : g.ids.map (g.tab.unfold ·.id) = q.asked.get.asserts.map (q.asked.get.tab.unfold ·.id))
    {a : AbstractPrefix (q.contextScript.sentPrefix header lits).exact.get} {k : Keyed}
    (h : (q.contextScript.sentPrefix header lits).absAsk g = some (a, k)) :
    ∃ s, ∃ V : Script, q.tree.absWith lits = some s ∧ V.HasTrees s ∧ k.text () = V.text header :=
  Script.abs_text q.contextScript_hasTrees (hg.trans q.asserts_unfold) h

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
variable {M : SolverModel}

end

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

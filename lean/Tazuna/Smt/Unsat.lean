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
    (∀ n σ, q.vars[n]? = some σ → n < q.tys.length → M.vars n = scodeV q.datatypes c σ (M₀.vars n)) ∧
    ∀ n, q.vars.length ≤ n → ∃ i, M.vars n = .int i

/-- No model where `P` holds and the sorts are kept satisfies the script's definitions and all its assertions: what
an unsat answer for the script's text says. -/
def NoModel (s : Script) (P : SolverModel → Prop) : Prop :=
  ∀ M : SolverModel, P M → WellSorted s.datatypes s.vars M → s.plan.Sat M → ∃ a ∈ s.tree.asserts, ¬ Holds M a

theorem NoModel.none {s : Script} {P : SolverModel → Prop} (h : NoModel s P) (M : SolverModel)
    (hP : ∀ f g l, P { M with defs := f, calls := g, lets := l }) (hS : WellSorted s.datatypes s.vars M) :
    ∃ a ∈ s.tree.asserts, ¬ Holds M a := by
  obtain ⟨f, g, l, hf⟩ := s.plan_conservative M
  obtain ⟨a, ha, hna⟩ := h _ (hP f g l) hS hf
  exact ⟨a, ha, fun hh => hna (by simpa [Holds, Term.denote_fields M f g l a] using hh)⟩

/-- `NoModel` of a script that holds a tree script, read over its trees. -/
theorem NoModel.none_trees {V : Script} {t : TreeScript} (hV : V.HasTrees t) {P : SolverModel → Prop}
    (h : NoModel V P) (M : SolverModel) (hP : ∀ f g l, P { M with defs := f, calls := g, lets := l })
    (hS : WellSorted t.datatypes t.vars M) : ∃ a ∈ t.asserts, ¬ Holds M a := by
  obtain ⟨a, ha, hna⟩ := h.none M hP (by rw [hV.datatypes, hV.vars]; exact hS)
  rw [hV.tree] at ha
  exact ⟨a, ha, hna⟩

/-- Z3's unsat answer to a question: no model of the question's script, or of a script that holds an abstract variant
of it. -/
structure Unsat (L : Layout) (T : TypeTable) (q : TypedScript) : Prop where
  sorts : SortsInhabited L T q.tys
  answered : NoModel q.script (VarsSorted L T q) ∨
    ∃ lits s, ∃ V : Script, q.script.tree.absWith lits = some s ∧ V.HasTrees s ∧ NoModel V (AbstractSorted L T q)

/-- A script's assertions hold in `M`, read over its trees or in its table alike. -/
theorem Script.holds_iff (S : Script) (h : ∀ x ∈ S.asserts, x.Valid S.tab) (M : SolverModel) :
    (∀ a ∈ S.tree.asserts, Holds M a) ↔ ∀ x ∈ S.asserts, S.tab.Holds M x := by
  simp only [Script.tree, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun x hx => TermTable.holds_tree (h x hx) M

namespace TypedScript

/-- One of the question's assertions fails in `M`, read in its table. -/
def Refuted (q : TypedScript) (M : SolverModel) : Prop :=
  ∃ x ∈ q.asked.context ++ q.asked.asserts, ¬ q.asked.tab.Holds M x

theorem refuted_iff (q : TypedScript) (M : SolverModel) : q.Refuted M ↔ ∃ a ∈ q.script.tree.asserts, ¬ Holds M a := by
  simp only [Refuted, Script.tree, script]
  constructor
  · rintro ⟨x, hx, hn⟩
    exact ⟨_, List.mem_map_of_mem hx, fun h => hn ((TermTable.holds_tree (q.asked.valid x hx) M).1 h)⟩
  · rintro ⟨_, ha, hn⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    exact ⟨x, hx, fun h => hn ((TermTable.holds_tree (q.asked.valid x hx) M).2 h)⟩

/-- A question's goals asked after a prefix that holds its context print the question's text. -/
theorem exact_text (q : TypedScript) {S : Script} (hS : S.HasTrees q.contextScript.tree) (header lits : List String)
    (g : Goals S.tab) (hg : g.ids.map (g.tab.unfold ·.id) = q.asked.asserts.map (q.asked.tab.unfold ·.id)) :
    ((S.sentPrefix header lits).exactAsk g).text () = q.script.text header := by
  rw [Script.exact_text _ hS.lt]
  refine Script.text_of_trees (s₁ := { S with tab := g.tab, asserts := S.asserts ++ g.ids }) (s₂ := q.script) ?_
    (fun x hx => (q.asked.valid x hx).1) ?_ hS.datatypes hS.vars hS.abstract hS.shows header
  · simp only [List.mem_append]
    rintro x (hx | hx)
    · exact g.le.lt (hS.lt x hx)
    · exact g.lt x hx
  · show (S.asserts ++ g.ids).map (g.tab.unfold ·.id) = (q.asked.context ++ q.asked.asserts).map (q.asked.tab.unfold ·.id)
    rw [List.map_append, List.map_append, hg,
      List.map_congr_left fun x hx => TermTable.unfold_le g.le (hS.lt x hx), hS.asserts]
    exact congrArg (· ++ _) (q.contextScript.hasTrees_tree q.contextScript_valid).asserts.symm

/-- A question's goals asked after the abstract variant of a prefix that holds its context print the text of a script
that holds the question's abstract variant. -/
theorem abs_text {q : TypedScript} {S : Script} (hS : S.HasTrees q.contextScript.tree) {header lits : List String}
    {g : Goals S.tab} (hg : g.ids.map (g.tab.unfold ·.id) = q.asked.asserts.map (q.asked.tab.unfold ·.id))
    {a : AbstractPrefix (S.sentPrefix header lits).exact.get.1} {k : Keyed}
    (h : (S.sentPrefix header lits).absAsk g = some (a, k)) :
    ∃ s, ∃ V : Script, q.script.tree.absWith lits = some s ∧ V.HasTrees s ∧ k.text () = V.text header := by
  have hg' : g.ids.map (g.tab.unfold ·.id) = (q.asked.asserts.map q.asked.tab.tree).map (⟨.bool, ·⟩) := by
    rw [hg, List.map_map]
    exact List.map_congr_left fun x hx => TermTable.unfold_tree (q.asked.valid x (List.mem_append_right _ hx))
  have e : ({ q.contextScript.tree with asserts := q.contextScript.tree.asserts ++ q.asked.asserts.map q.asked.tab.tree } :
      TreeScript) = q.script.tree := by
    simp only [Script.tree, contextScript, script, List.map_append]
  rw [← e]
  exact Script.abs_text hS hg' h

end TypedScript

/-- What a request sends: its question's goals after a prefix that holds the question's context. -/
theorem Request.sent (r : Request) : ∃ (S : Script) (lits : List String) (g : Goals S.tab),
    S.HasTrees r.script.contextScript.tree ∧
      g.ids.map (g.tab.unfold ·.id) = r.script.asked.asserts.map (r.script.asked.tab.unfold ·.id) ∧
      r.prefixed = ⟨S.sentPrefix r.header lits, g⟩ := by
  have own (s : TypedScript) (header : List String) : ∃ (S : Script) (lits : List String) (g : Goals S.tab),
      S.HasTrees s.contextScript.tree ∧ g.ids.map (g.tab.unfold ·.id) = s.asked.asserts.map (s.asked.tab.unfold ·.id) ∧
        s.prefixed header = ⟨S.sentPrefix header lits, g⟩ :=
    ⟨_, _, s.goals, s.contextScript.hasTrees_tree s.contextScript_valid, rfl, Script.sharedPrefix_ask _ _ _⟩
  rcases r with ⟨q, header, ⟨_, rfl⟩, r⟩ | ⟨s, header⟩
  · cases r with
    | bound => exact own q.bound header
    | target j => exact own (q.target j) header
    | breaks g =>
      refine ⟨_, ?lits, q.anyGoals (q.goalsOf_goals g), q.targets_hasTrees (q.goalsOf_goals g), rfl, ?_⟩
      rotate_left
      exact Script.sharedPrefix_ask (q.kind.targetsScript q.datatypes q.tys q.vars) header _
    | breaksAny =>
      refine ⟨_, ?anyLits, q.anyGoals fun _ h => h, q.targets_hasTrees fun _ h => h, rfl, ?_⟩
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
    ∃ lits s, ∃ V : Script, r.script.script.tree.absWith lits = some s ∧ V.HasTrees s ∧ k.text () = V.text r.header := by
  obtain ⟨S, lits, g, hS, hg, he⟩ := r.sent
  revert a h
  rw [he]
  intro a h
  exact ⟨lits, TypedScript.abs_text hS hg h⟩

/-- Z3's unsat answer, read in the question's table: every model whose variables are in their sorts fails one of the
question's assertions. -/
theorem Unsat.refutes {L : Layout} {q : TypedScript} (h : Unsat L T q) (M : SolverModel)
    (hM : ∀ n (h : n < q.tys.length), VarSorted L T q.tys[n] (M.vars n)) (hS : WellSorted q.datatypes q.vars M) :
    q.Refuted M := by
  refine (q.refuted_iff M).2 (Classical.byContradiction fun hno => ?_)
  have hall : ∀ a ∈ q.script.tree.asserts, Holds M a := fun a ha =>
    Classical.byContradiction fun hna => hno ⟨a, ha, hna⟩
  rcases h.answered with hn | ⟨_, s, V, hs, hV, hn⟩
  · obtain ⟨a, ha, hna⟩ := hn.none M (fun _ _ _ => hM) hS
    exact hna (hall a ha)
  · obtain ⟨M₂, c, hv, hi, hS₂, hall₂⟩ := abs_model hs M hall hS
    obtain ⟨a, ha, hna⟩ := NoModel.none_trees hV hn M₂ (fun _ _ _ => ⟨M, c, hM, fun n σ hn _ => hv n σ hn, hi⟩) hS₂
    exact hna (hall₂ a ha)

theorem Unsat.refutes_at {L : Layout} {q : TypedScript} (h : Unsat L T q) {tys : List Ty} (ht : q.tys = tys)
    (hd : L.datatypes? T = some q.datatypes) (hv : q.tys.mapM L.sort? = some q.vars) (M : SolverModel)
    (hM : ∀ n (h : n < tys.length), VarSorted L T tys[n] (M.vars n)) (hS : LayoutSorted L T tys M) : q.Refuted M := by
  subst ht; exact h.refutes M hM (hS _ _ hd hv)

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

/-- A question about a target whose goal folds to `false` fails in every model. -/
theorem questions_goalFalse [Runnable v] {chk : Checked P v} {coded : StateCoded L lf} {inp : SymInput L v lf senv.nT}
    {gs : List FaultTarget} {qs : List (Question L v lf senv.nT)}
    (hq : questions L P v senv chk coded inp = (gs, qs)) :
    ∀ q ∈ qs, q.goalFalse = true → ∀ M, q.ask.Refuted M := by
  intro q hq' hd M
  rcases mem_questions hq hq' with rfl | ⟨j, g, f, hj, rfl⟩
  · cases hd
  · rw [List.getElem?_zip_eq_some] at hj
    obtain ⟨-, hf⟩ := hj
    rw [TermTable.falses_eq, List.getElem?_map, Option.map_eq_some_iff] at hf
    obtain ⟨x, hx, rfl⟩ := hf
    refine ⟨x, ?_, TermTable.not_holds_of_folds hd M⟩
    simp only [QuestionEnv.target, List.mem_append, hx, Option.toList_some, List.mem_singleton,
      or_true]

end

end Tazuna.Smt

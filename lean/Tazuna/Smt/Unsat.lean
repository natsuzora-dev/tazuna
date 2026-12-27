import Tazuna.Smt.Prove
import Tazuna.Semantics.After
import Tazuna.Smt.StrCodeThm
import Tazuna.Smt.Sent

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

/-- The tree `c` holds in the model `M`: what a script's assertion means. -/
def Holds (M : SolverModel) (c : Term .bool) : Prop := (c.denote M).toBool = true

def RequestSorted {Sg : Ir.Signatures} (L : Layout Sg) (T : TypeTable) (e : Ty) (w : Val) : Prop :=
  ∃ d n k vals, L.find? (.dsl .request [e]) = some (d, n) ∧ w = .ctor d k vals ∧
    ((∃ fs, (L.requests.fields e)[k]? = some fs ∧ SortedVs L T fs vals) ∨ (L.requests.fields e = [] ∧ k = 0 ∧ vals = []))

def VarSorted {Sg : Ir.Signatures} (L : Layout Sg) (T : TypeTable) : Ty → Val → Prop
  | .dsl .request [e], w => RequestSorted L T e w
  | t, w => Sorted L T t w

theorem varSorted_of_sorted {Sg : Ir.Signatures} {L : Layout Sg} {t : Ty} {w : Val} (h : Sorted L T t w) : VarSorted L T t w := by
  unfold VarSorted
  split
  · simp [Sorted] at h
  · exact h

def LayoutSorted {Sg : Ir.Signatures} (L : Layout Sg) (T : TypeTable) (tys : List Ty) (M : SolverModel) : Prop :=
  ∀ dts vars, L.datatypes? T = some dts → tys.mapM L.sort? = some vars → WellSorted dts vars M

def SortsInhabited {Sg : Ir.Signatures} (L : Layout Sg) (T : TypeTable) (tys : List Ty) : Prop :=
  ∃ M : SolverModel, (∀ n (h : n < tys.length), VarSorted L T tys[n] (M.vars n)) ∧ LayoutSorted L T tys M

def VarsSorted {Sg : Ir.Signatures} (L : Layout Sg) (T : TypeTable) (q : TypedScript) (M : SolverModel) : Prop :=
  ∀ n (h : n < q.tys.length), VarSorted L T q.tys[n] (M.vars n)

def AbstractSorted {Sg : Ir.Signatures} (L : Layout Sg) (T : TypeTable) (q : TypedScript) (M : SolverModel) : Prop :=
  ∃ M₀ c, VarsSorted L T q M₀ ∧
    (∀ n σ, q.vars[n]? = some σ → n < q.tys.length → M.vars n = scodeV q.datatypes c σ (M₀.vars n)) ∧
    ∀ n, q.vars.length ≤ n → ∃ i, M.vars n = .int i

/-- No model where `P` holds and the sorts are kept satisfies the script's definitions and all its assertions: what
an unsat answer for the script's text says. -/
def NoModel {t : TermTable} (s : Script t) (P : SolverModel → Prop) : Prop :=
  ∀ M : SolverModel, P M → WellSorted s.datatypes s.vars M → s.plan.Sat M → ∃ a ∈ s.tree.asserts, ¬ Holds M a

theorem NoModel.none {t : TermTable} {s : Script t} {P : SolverModel → Prop} (h : NoModel s P) (M : SolverModel)
    (hP : ∀ f g l, P { M with defs := f, calls := g, lets := l }) (hS : WellSorted s.datatypes s.vars M) :
    ∃ a ∈ s.tree.asserts, ¬ Holds M a := by
  obtain ⟨f, g, l, hf⟩ := s.plan_conservative M
  obtain ⟨a, ha, hna⟩ := h _ (hP f g l) hS hf
  exact ⟨a, ha, fun hh => hna (by simpa [Holds, Term.denote_fields M f g l a] using hh)⟩

/-- Z3's unsat answer to a question: no model of the question's script, or of a script that means an abstract variant
of it. -/
structure Unsat {Sg : Ir.Signatures} (L : Layout Sg) (T : TypeTable) (q : TypedScript) : Prop where
  sorts : SortsInhabited L T q.tys
  answered : NoModel q.script (VarsSorted L T q) ∨
    ∃ lits u, ∃ V : Script u, q.script.tree.absWith lits = some V.tree ∧ NoModel V (AbstractSorted L T q)

/-- A script's assertions hold in `M`, read over its trees or in its table alike. -/
theorem Script.holds_iff {t : TermTable} (S : Script t) (M : SolverModel) :
    (∀ a ∈ S.tree.asserts, Holds M a) ↔ ∀ x ∈ S.asserts, t.Holds M x := by
  simp only [Script.tree, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun x hx => TermTable.holds_tree (S.valid x hx) M

namespace TypedScript

theorem refuted_iff (q : TypedScript) (M : SolverModel) : q.Refuted M ↔ ∃ a ∈ q.script.tree.asserts, ¬ Holds M a := by
  simp only [Refuted, Script.tree, script]
  constructor
  · rintro ⟨x, hx, hn⟩
    exact ⟨_, List.mem_map_of_mem hx, fun h => hn ((TermTable.holds_tree (q.asked.val.valid x hx) M).1 h)⟩
  · rintro ⟨_, ha, hn⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    exact ⟨x, hx, fun h => hn ((TermTable.holds_tree (q.asked.val.valid x hx) M).2 h)⟩

/-- A question's goals asked after a prefix that means its context print the question's text. -/
theorem exact_text (q : TypedScript) {t : TermTable} {S : Script t} (hS : S.tree = q.contextScript.tree)
    (header lits : List String) (g : Goals t)
    (hg : g.val.val.map g.tab.tree = q.asked.val.asserts.map q.asked.tab.tree) :
    ((S.sentPrefix header lits).exactAsk g).text () = q.script.text header := by
  rw [Script.exact_text]
  refine Script.text_of_trees ?_ header
  rw [Script.tree_append (S.rebase g.le) g.val.val g.val.valid, Script.tree_rebase, hS]
  dsimp only [Script.rebase]
  rw [hg]
  simp only [Script.tree, contextScript, script, List.map_append]

/-- A question's goals asked after the abstract variant of a prefix that means its context print the text of a script
that means the question's abstract variant. -/
theorem abs_text {q : TypedScript} {t : TermTable} {S : Script t} (hS : S.tree = q.contextScript.tree)
    {header lits : List String} {g : Goals t} (hg : g.val.val.map g.tab.tree = q.asked.val.asserts.map q.asked.tab.tree)
    {a : AbstractPrefix (S.sentPrefix header lits).exact.get} {k : Keyed}
    (h : (S.sentPrefix header lits).absAsk g = some (a, k)) :
    ∃ u, ∃ V : Script u, q.script.tree.absWith lits = some V.tree ∧ k.text () = V.text header := by
  have e : ({ S.tree with asserts := S.tree.asserts ++ g.val.val.map g.tab.tree } : TreeScript) = q.script.tree := by
    rw [hS, hg]
    simp only [Script.tree, contextScript, script, List.map_append]
  rw [← e]
  exact Script.abs_text h

end TypedScript

def Prefixed.Sends (p : Prefixed) (q : TypedScript) (header : List String) : Prop :=
  ∃ (t : TermTable) (S : Script t) (lits : List String) (g : Goals t), S.tree = q.contextScript.tree ∧
    g.val.val.map g.tab.tree = q.asked.val.asserts.map q.asked.tab.tree ∧ p = ⟨S.sentPrefix header lits, g⟩

theorem TypedScript.prefixed_sends (q : TypedScript) (header : List String) : (q.prefixed header).Sends q header :=
  ⟨_, _, _, q.goals, rfl, rfl, Script.sharedPrefix_ask _ _ _⟩

theorem Prefixed.Sends.exact_text {p : Prefixed} {q : TypedScript} {header : List String} (h : p.Sends q header) :
    (p.pre.exactAsk p.goals).text () = q.script.text header := by
  obtain ⟨_, S, lits, g, hS, hg, rfl⟩ := h
  exact q.exact_text hS header lits g hg

theorem Prefixed.Sends.abs_text {p : Prefixed} {q : TypedScript} {header : List String} (h : p.Sends q header)
    {a : AbstractPrefix p.pre.exact.get} {k : Keyed} (ha : p.pre.absAsk p.goals = some (a, k)) :
    ∃ lits u, ∃ V : Script u, q.script.tree.absWith lits = some V.tree ∧ k.text () = V.text header := by
  obtain ⟨_, S, lits, g, hS, hg, rfl⟩ := h
  exact ⟨lits, TypedScript.abs_text hS hg ha⟩

/-- A goal built from a table keeps the trees of the assertions the table holds, so asked after them in that table it sends the
question asked in the goal's own. -/
theorem Prefixed.sends_goal {t : TermTable} {S : Script t} {q : TypedScript} {g : Goals t} (header : List String)
    (hS : S.tree = q.contextScript.tree) (hg : g.val.val.map g.tab.tree = q.asked.val.asserts.map q.asked.tab.tree) :
    ((S.sharedPrefix header).ask g).Sends q header :=
  ⟨_, S, _, g, hS, hg, Script.sharedPrefix_ask _ _ _⟩

theorem QuestionEnv.goal_tree (q : QuestionEnv) (r : Build q.kind.tab (TmIn · .bool)) {xs : List (Tm .bool)} (hx : ∀ x ∈ xs, x.Valid q.kind.tab) :
    xs.map q.kind.tab.tree = (xs ++ []).map r.tab.tree := by
  rw [List.append_nil]
  exact List.map_congr_left fun x h => (TermTable.tree_le r.le (hx x h).1).symm

theorem Request.sent (r : Request) : r.prefixed.Sends r.posed.full r.header := by
  rcases r with ⟨q, header, ⟨_, rfl⟩, r⟩ | ⟨q, header, ⟨_, rfl⟩, r⟩ | ⟨s, header⟩
  · cases r with
    | bound => exact q.bound.prefixed_sends header
    | target j => exact (q.target j).prefixed_sends header
  · refine Prefixed.sends_goal header ?_ rfl
    simp only [Script.tree, TypedScript.contextScript, TypedScript.script, Request.posed, QuestionEnv.pose, QuestionEnv.poseWith,
      QuestionEnv.askWith, q.goal_tree r fun _ => q.kind.valid_targetsContext]
    rfl
  · exact s.full.prefixed_sends header

theorem Request.first_sent (r : Request) {p : Prefixed} (h : r.first? = some p) :
    ∃ f, r.posed.first? = some f ∧ p.Sends f.ask r.header := by
  rcases r with ⟨q, header, ⟨_, rfl⟩, r⟩ | ⟨q, header, ⟨_, rfl⟩, r⟩ | ⟨s, header⟩
  · cases r with
    | bound => cases h
    | target j => cases h; exact ⟨_, rfl, (q.targetFirst j).ask.prefixed_sends header⟩
  · cases h
    refine ⟨_, rfl, Prefixed.sends_goal header ?_ rfl⟩
    simp only [Script.tree, TypedScript.contextScript, TypedScript.script, q.goal_tree r fun _ => q.kind.valid_firstContext]
    rfl
  · obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨f, hf, f.ask.prefixed_sends header⟩

/-- Z3's unsat answer, read in the question's table: every model whose variables are in their sorts fails one of the
question's assertions. -/
theorem Unsat.refutes {Sg : Ir.Signatures} {L : Layout Sg} {q : TypedScript} (h : Unsat L T q) (M : SolverModel)
    (hM : ∀ n (h : n < q.tys.length), VarSorted L T q.tys[n] (M.vars n)) (hS : WellSorted q.datatypes q.vars M) :
    q.Refuted M := by
  refine (q.refuted_iff M).2 (Classical.byContradiction fun hno => ?_)
  have hall : ∀ a ∈ q.script.tree.asserts, Holds M a := fun a ha =>
    Classical.byContradiction fun hna => hno ⟨a, ha, hna⟩
  rcases h.answered with hn | ⟨_, _, V, hs, hn⟩
  · obtain ⟨a, ha, hna⟩ := hn.none M (fun _ _ _ => hM) hS
    exact hna (hall a ha)
  · obtain ⟨M₂, c, hv, hi, hS₂, hall₂⟩ := abs_model hs M hall hS
    obtain ⟨a, ha, hna⟩ := hn.none M₂ (fun _ _ _ => ⟨M, c, hM, fun n σ hn _ => hv n σ hn, hi⟩) hS₂
    exact hna (hall₂ a ha)

theorem Unsat.refutes_at {Sg : Ir.Signatures} {L : Layout Sg} {q : TypedScript} (h : Unsat L T q) {tys : List Ty} (ht : q.tys = tys)
    (hd : L.datatypes? T = some q.datatypes) (hv : q.tys.mapM L.sort? = some q.vars) (M : SolverModel)
    (hM : ∀ n (h : n < tys.length), VarSorted L T tys[n] (M.vars n)) (hS : LayoutSorted L T tys M) : q.Refuted M := by
  subst ht; exact h.refutes M hM (hS _ _ hd hv)

def Posed.Unsat {Sg : Ir.Signatures} (L : Layout Sg) (T : TypeTable) (p : Posed) : Prop :=
  Smt.Unsat L T p.full ∨ ∃ f, p.first? = some f ∧ Smt.Unsat L T f.ask

theorem Posed.Unsat.refutes_at {Sg : Ir.Signatures} {L : Layout Sg} {p : Posed} (h : p.Unsat L T) {tys : List Ty}
    (ht : p.full.tys = tys) (hd : L.datatypes? T = some p.full.datatypes) (hv : p.full.tys.mapM L.sort? = some p.full.vars)
    (M : SolverModel) (hM : ∀ n (h : n < tys.length), VarSorted L T tys[n] (M.vars n)) (hS : LayoutSorted L T tys M) :
    p.full.Refuted M := by
  rcases h with h | ⟨f, -, h⟩
  · exact h.refutes_at ht hd hv M hM hS
  · exact f.narrows M (h.refutes_at (f.tys.trans ht) (f.datatypes ▸ hd) (by rw [f.tys, f.vars]; exact hv) M hM hS)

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
variable {T : Ir.Program} {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v}
    {senv : ServiceEnv L v lf}

theorem questions_goalFalse [Runnable v] {chk : Checked v} {coded : StateCoded L lf} {inp : SymInput lf senv.nT}
    {gs : List FaultTarget} {qs : List (Question L v lf senv.nT)}
    (hq : questions L v senv chk coded inp = (gs, qs)) :
    ∀ q ∈ qs, q.goalFalse = true → ∀ M, q.ask.full.Refuted M := by
  intro q hq' hd M
  rcases mem_questions hq hq' with rfl | ⟨j, g, f, hj, rfl⟩
  · cases hd
  · rw [List.getElem?_zip_eq_some] at hj
    obtain ⟨-, hf⟩ := hj
    rw [KindTable.falses, TermTable.falses, List.map_map, List.getElem?_map, Option.map_eq_some_iff] at hf
    obtain ⟨x, hx, rfl⟩ := hf
    refine ⟨x.2, ?_, TermTable.not_holds_of_folds hd M⟩
    simp only [QuestionEnv.script, QuestionEnv.target, Rooted.of_val, List.mem_append, hx, Option.map_some, Option.toList_some, List.mem_singleton,
      or_true]

end

end Tazuna.Smt

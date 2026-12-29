import Tazuna.Smt.Prove
import Tazuna.Semantics.After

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

/-- Z3's unsat answer to a question: no model of the question's script, or of what a model of the question gives a model
of. -/
structure Unsat {Sg : Ir.Signatures} (L : Layout Sg) (T : TypeTable) (q : TypedScript) : Prop where
  sorts : SortsInhabited L T q.tys
  answered : NoModel q.script (VarsSorted L T q) ∨
    ∃ w : Implied q.Held, NoModel w.script fun _ => True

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

end TypedScript

theorem Request.text_text (r : Request) : r.text.text () = r.posed.script.text r.header := rfl

/-- Z3's unsat answer, read in the question's table: every model whose variables are in their sorts fails one of the
question's assertions. -/
theorem Unsat.refutes {Sg : Ir.Signatures} {L : Layout Sg} {q : TypedScript} (h : Unsat L T q) (M : SolverModel)
    (hM : ∀ n (h : n < q.tys.length), VarSorted L T q.tys[n] (M.vars n)) (hS : WellSorted q.datatypes q.vars M) :
    q.Refuted M := by
  refine (q.refuted_iff M).2 (Classical.byContradiction fun hno => ?_)
  have hall : ∀ a ∈ q.script.tree.asserts, Holds M a := fun a ha =>
    Classical.byContradiction fun hna => hno ⟨a, ha, hna⟩
  rcases h.answered with hn | ⟨w, hn⟩
  · obtain ⟨a, ha, hna⟩ := hn.none M (fun _ _ _ => hM) hS
    exact hna (hall a ha)
  · obtain ⟨M', hS', hall'⟩ := w.model M ⟨hS, fun x hx => Classical.byContradiction fun hx' =>
      hno ((q.refuted_iff M).1 ⟨x, hx, hx'⟩)⟩
    obtain ⟨a, ha, hna⟩ := hn.none M' (fun _ _ _ => trivial) hS'
    exact hna ((w.script.holds_iff M').2 hall' a ha)

theorem Unsat.refutes_at {Sg : Ir.Signatures} {L : Layout Sg} {q : TypedScript} (h : Unsat L T q) {tys : List Ty} (ht : q.tys = tys)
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
variable {T : Ir.Program} {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v}
    {senv : ServiceEnv L v lf}

theorem questions_goalFalse [Runnable v] {chk : Checked v} {coded : StateCoded L lf} {inp : SymInput lf senv.nT}
    {gs : List FaultTarget} {qs : List (Question L v lf senv.nT)}
    (hq : questions L v senv chk coded inp = (gs, qs)) :
    ∀ q ∈ qs, q.goalFalse = true → ∀ M, q.ask.Refuted M := by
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

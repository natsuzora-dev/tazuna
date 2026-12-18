import Tazuna.Smt.Prove
import Tazuna.Semantics.After
import Tazuna.Smt.StrCodeThm
import Tazuna.Smt.Sent

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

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

/-- `NoModel` of a tree script's script, read over its trees. -/
theorem NoModel.none_tree {s : TreeScript} {P : SolverModel → Prop} (h : NoModel s.script P) (M : SolverModel)
    (hP : ∀ f g l, P { M with defs := f, calls := g, lets := l }) (hS : WellSorted s.datatypes s.vars M) :
    ∃ a ∈ s.asserts, ¬ Holds M a := by
  obtain ⟨a, ha, hna⟩ := h.none M hP hS
  rw [TreeScript.meaning_script] at ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  exact ⟨b, hb, by simpa [Holds] using hna⟩

structure Unsat (L : Layout) (T : TypeTable) (q : TypedScript) : Prop where
  sorts : SortsInhabited L T q.tys
  answered : NoModel q.tree.script (VarsSorted L T q) ∨
    ∃ lits s, q.tree.absWith lits = some s ∧ NoModel s.script (AbstractSorted L T q)

/-- A question's goals asked after its context print the question's text. -/
theorem TypedScript.exact_text (q : TypedScript) (header lits : List String)
    (g : Goals (q.contextScript.sentPrefix header lits).exact.get.script.tab)
    (hg : g.ids.map (g.tab.unfold ·.id) = q.asked.get.asserts.map (q.asked.get.tab.unfold ·.id)) :
    ((q.contextScript.sentPrefix header lits).exactAsk g).text () = q.tree.script.text header :=
  Script.exact_text q.contextScript_hasTrees header lits g (hg.trans q.asserts_unfold)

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
    ∃ s, q.tree.absWith lits = some s ∧ k.text () = s.script.text header :=
  Script.abs_text q.contextScript_hasTrees (hg.trans q.asserts_unfold) h

theorem Unsat.noModel {L : Layout} {q : TypedScript} (h : Unsat L T q) (M : SolverModel)
    (hM : ∀ n (h : n < q.tys.length), VarSorted L T q.tys[n] (M.vars n)) (hS : WellSorted q.datatypes q.vars M) :
    ∃ a ∈ q.tree.asserts, ¬ Holds M a := by
  refine Classical.byContradiction fun hno => ?_
  have hall : ∀ a ∈ q.tree.asserts, Holds M a := fun a ha => Classical.byContradiction fun hna => hno ⟨a, ha, hna⟩
  rcases h.answered with hn | ⟨_, s, hs, hn⟩
  · obtain ⟨a, ha, hna⟩ := NoModel.none_tree (s := q.tree) hn M (fun _ _ _ => hM) hS
    exact hna (hall a ha)
  · obtain ⟨M₂, c, hv, hi, hS₂, hall₂⟩ := abs_model hs M hall hS
    obtain ⟨a, ha, hna⟩ := NoModel.none_tree hn M₂ (fun _ _ _ => ⟨M, c, hM, fun n σ hn _ => hv n σ hn, hi⟩) hS₂
    exact hna (hall₂ a ha)

theorem Unsat.noModel_at {L : Layout} {q : TypedScript} (h : Unsat L T q) {tys : List Ty} (ht : q.tys = tys)
    (hd : L.datatypes? T = some q.datatypes) (hv : q.tys.mapM L.sort? = some q.vars) (M : SolverModel)
    (hM : ∀ n (h : n < tys.length), VarSorted L T tys[n] (M.vars n)) (hS : LayoutSorted L T tys M) :
    ∃ a ∈ q.tree.asserts, ¬ Holds M a := by
  subst ht; exact h.noModel M hM (hS _ _ hd hv)

section
variable {M : SolverModel}

theorem holds_not (a : Term .bool) : Holds M (.not a) ↔ ¬ Holds M a := by
  simp [Holds, Term.denote, Val.toBool]

theorem holds_or (a b : Term .bool) : Holds M (.or a b) ↔ Holds M a ∨ Holds M b := by
  simp [Holds, Term.denote, Val.toBool]

theorem holds_anyT (ts : List (Term .bool)) : Holds M (anyT ts) ↔ ∃ t ∈ ts, Holds M t := by
  simp [Holds, anyT_denote, Val.toBool]

theorem holds_allT_rules (rules : List (String × Term .bool)) : Holds M (allT (rules.map (·.2))) ↔ brokenIn M rules = [] := by
  rw [brokenIn_nil]; simp [Holds, allT_denote, Val.toBool]

theorem mem_brokenIn {rules : List (String × Term .bool)} {n : String} (h : n ∈ brokenIn M rules) :
    ∃ rule ∈ rules, ¬ Holds M rule.2 ∧ rule.1 = n := by
  simp only [brokenIn, List.mem_filterMap] at h
  obtain ⟨⟨a, b⟩, hm, h⟩ := h
  split at h
  · cases h
  · rename_i hb
    cases h
    exact ⟨(a, b), hm, by simpa [Holds] using hb, rfl⟩

theorem mem_ruleNames {rules : List (String × Term .bool)} {rule : String × Term .bool} (hm : rule ∈ rules) :
    rule.1 ∈ ruleNames rules :=
  (mem_dedupBy (fun _ _ => beq_iff_eq) _ _).2 (List.mem_map_of_mem hm)

theorem holds_brokenT {rules : List (String × Term .bool)} {rule : String × Term .bool} (hm : rule ∈ rules)
    (hb : ¬ Holds M rule.2) : Holds M (brokenT rule.1 rules) := by
  unfold brokenT
  rw [holds_anyT]
  exact ⟨.not rule.2, List.mem_filterMap.2 ⟨rule, hm, by simp⟩, (holds_not _).2 hb⟩

theorem brokenT_of_mem {rules : List (String × Term .bool)} {r : String} (h : r ∈ brokenIn M rules) :
    r ∈ ruleNames rules ∧ Holds M (brokenT r rules) := by
  obtain ⟨rule, hm, hb, rfl⟩ := mem_brokenIn h
  exact ⟨mem_ruleNames hm, holds_brokenT hm hb⟩

end

section
variable {L : Layout} {M : SolverModel} {d e : Ty}

theorem mem_instBroken {cs : InstanceChecks} {n : String} (h : n ∈ instBroken M cs) :
    ∃ c ∈ cs.slots, Holds M c.occupied ∧ n ∈ brokenIn M c.rules := by
  simp only [instBroken, List.mem_flatMap, List.mem_mergeSort, List.mem_filter] at h
  obtain ⟨c, ⟨hc, ho⟩, hn⟩ := h
  exact ⟨c, hc, ho, hn⟩

theorem instBroken_nil {cs : InstanceChecks} (h : instBroken M cs = []) :
    ∀ c ∈ cs.slots, Holds M c.occupied → brokenIn M c.rules = [] := by
  intro c hc ho
  apply List.eq_nil_iff_forall_not_mem.2
  intro n hn
  have : n ∈ instBroken M cs := by
    simp only [instBroken, List.mem_flatMap, List.mem_mergeSort, List.mem_filter]
    exact ⟨c, ⟨hc, ho⟩, hn⟩
  rw [h] at this
  cases this

theorem instHold_of_nil : (ms : List (MachineV T d e)) → (checks : PerMachine (fun _ => InstanceChecks) ms) →
    checksBroken M ms checks = [] → Holds M (allT (checks.toList.map instHoldT))
  | [], .nil, _ => holds_tt
  | m :: ms, .cons cs rest, h => by
    simp only [checksBroken, List.append_eq_nil_iff, List.map_eq_nil_iff] at h
    simp only [PerMachine.toList, List.map_cons]
    rw [show allT (instHoldT cs :: rest.toList.map instHoldT) = .and (instHoldT cs) (allT (rest.toList.map instHoldT))
      from rfl, holds_and]
    refine ⟨?_, instHold_of_nil ms rest h.2⟩
    unfold instHoldT
    rw [holds_allT]
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    rw [holds_or, holds_not, holds_allT_rules]
    by_cases ho : Holds M c.occupied
    · exact .inr (instBroken_nil h.1 c hc ho)
    · exact .inl ho

theorem nil_of_instHold : (ms : List (MachineV T d e)) → (checks : PerMachine (fun _ => InstanceChecks) ms) →
    Holds M (allT (checks.toList.map instHoldT)) → checksBroken M ms checks = []
  | [], .nil, _ => rfl
  | m :: ms, .cons cs rest, h => by
    simp only [PerMachine.toList, List.map_cons] at h
    rw [show allT (instHoldT cs :: rest.toList.map instHoldT) = .and (instHoldT cs) (allT (rest.toList.map instHoldT))
      from rfl, holds_and] at h
    simp only [checksBroken, List.append_eq_nil_iff, List.map_eq_nil_iff]
    refine ⟨List.eq_nil_iff_forall_not_mem.2 fun n hn => ?_, nil_of_instHold ms rest h.2⟩
    obtain ⟨c, hc, ho, hn⟩ := mem_instBroken hn
    have hhold := (holds_allT _).1 h.1 _ (List.mem_map_of_mem hc)
    rw [holds_or, holds_not, holds_allT_rules] at hhold
    rcases hhold with hno | hnil
    · exact hno ho
    · rw [hnil] at hn; cases hn

theorem instBrokenT_of_mem : (ms : List (MachineV T d e)) → (checks : PerMachine (fun _ => InstanceChecks) ms) →
    {b : InvariantRule} → b ∈ checksBroken M ms checks →
    ∃ mc ∈ checks.toSigma, b.machine = some mc.1.name ∧
      b.rule ∈ ruleNames (mc.2.slots.flatMap (·.rules)) ∧ Holds M (instBrokenT b.rule [mc.2])
  | [], .nil, _, h => by cases h
  | m :: ms, .cons cs rest, b, h => by
    simp only [checksBroken, List.mem_append, List.mem_map] at h
    rcases h with ⟨n, h, rfl⟩ | h
    · obtain ⟨c, hc, ho, hn⟩ := mem_instBroken h
      obtain ⟨rule, hm, hb, rfl⟩ := mem_brokenIn hn
      refine ⟨⟨m, cs⟩, by simp [PerMachine.toSigma], rfl, mem_ruleNames (List.mem_flatMap.2 ⟨c, hc, hm⟩), ?_⟩
      unfold instBrokenT
      rw [holds_anyT]
      exact ⟨_, List.mem_flatMap.2 ⟨cs, List.mem_singleton_self _, List.mem_map_of_mem hc⟩,
        (holds_and _ _).2 ⟨ho, holds_brokenT hm hb⟩⟩
    · obtain ⟨mc, hmc, rest'⟩ := instBrokenT_of_mem ms rest h
      exact ⟨mc, by simp [hmc], rest'⟩

end

end Tazuna.Smt

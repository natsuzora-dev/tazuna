import Tazuna.Smt.Prove
import Tazuna.Semantics.After
import Tazuna.Smt.StrCodeThm
import Tazuna.Smt.Sent

/-! What a solver's answer means of a question: no model of its script among the SMT-LIB structures for it
(`NoModel`), an unsat answer (`Unsat`) with the sorts its variables range over, and the `Holds` facts about the rule
and machine-instance terms the questions are built from. -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- A value of an effect type's datatype: one of its variants, request kinds then own kinds, with fields of their
sorts, or the one constructor the datatype gets when no kind exists. `Sorted` holds of no effect value: only a commute
question has variables of an effect type. -/
def EffectSorted (L : Layout) (e : Ty) (w : Val) : Prop :=
  ∃ d n k vals, L.find? (.dsl .effect [e]) = some (d, n) ∧ w = .ctor d k vals ∧
    ((∃ fs, (L.effectFields e)[k]? = some fs ∧ SortedVs L fs vals) ∨ (L.effectFields e = [] ∧ k = 0 ∧ vals = []))

/-- A value of the sort a script declares a variable of the type at. -/
def VarSorted (L : Layout) : Ty → Val → Prop
  | .dsl .effect [e], w => EffectSorted L e w
  | t, w => Sorted L t w

theorem varSorted_of_sorted {L : Layout} {t : Ty} {w : Val} (h : Sorted L t w) : VarSorted L t w := by
  unfold VarSorted
  split
  · simp [Sorted] at h
  · exact h

/-- The model is an SMT-LIB structure (`WellSorted`) for the declarations of every question built from the layout
whose variables have the types `tys`: such a question declares the layout's datatypes and each variable at its type's
sort. -/
def LayoutSorted (L : Layout) (tys : List Ty) (M : Model) : Prop :=
  ∀ dts vars, L.datatypes? = some dts → tys.mapM L.sort? = some vars → WellSorted dts vars M

/-- Every variable's sort holds a value, as SMT-LIB requires of every sort a script declares: some SMT-LIB structure
for the declarations has variables of the types. -/
def SortsInhabited (L : Layout) (tys : List Ty) : Prop :=
  ∃ M : Model, (∀ n (h : n < tys.length), VarSorted L tys[n] (M.vars n)) ∧ LayoutSorted L tys M

/-- The model's variables hold values of the sorts of the question's types, strings among them only of SMT-LIB's
domain (`Sorted`). -/
def VarsSorted (L : Layout) (q : TypedScript) (M : Model) : Prop :=
  ∀ n (h : n < q.tys.length), VarSorted L q.tys[n] (M.vars n)

/-- The model's variables hold, by one coding `c` of strings, the values of a model with sorted variables
(`VarsSorted`) with strings as codes, each by the sort the script declares it at (`scodeV`); the literals' variables
the variant adds hold Ints. -/
def AbstractSorted (L : Layout) (q : TypedScript) (M : Model) : Prop :=
  ∃ M₀ c, VarsSorted L q M₀ ∧
    (∀ n σ, q.script.vars[n]? = some σ → n < q.tys.length → M.vars n = scodeV q.script.datatypes c σ (M₀.vars n)) ∧
    ∀ n, q.script.vars.length ≤ n → ∃ i, M.vars n = .int i

/-- No model of the script satisfying `P` that is an SMT-LIB structure for the script's declarations (`WellSorted`)
and gives each shared definition its body's value, as `define-fun` does (`Defs.Sat`), satisfies every assertion. -/
def NoModel (s : Script) (P : Model → Prop) : Prop :=
  ∀ M : Model, P M → WellSorted s.datatypes s.vars M → (Term.extracts (s.asserts.map (⟨_, ·⟩)) {}).2.Sat M →
    ∃ a ∈ s.asserts, ¬ Holds M a

/-- A script with no model whatever its definitions: its assertions, terms the encoding built, read none, and every
model has a variant that differs only in the definitions and satisfies them (`shared_conservative`). -/
theorem NoModel.none {s : Script} {P : Model → Prop} (h : NoModel s P) (M : Model)
    (hP : ∀ f, P { M with defs := f }) (hS : WellSorted s.datatypes s.vars M) : ∃ a ∈ s.asserts, ¬ Holds M a := by
  obtain ⟨f, hf⟩ := shared_conservative (s.asserts.map (⟨_, ·⟩)) M
  obtain ⟨a, ha, hna⟩ := h _ (hP f) hS hf
  exact ⟨a, ha, fun hh => hna (by simpa [Holds, Term.denote_defs M f a] using hh)⟩

/-- The solver found no model of a script it read for the question: of its script, no model whose variables hold
values of the sorts of the question's types (`VarsSorted`); or of the abstract variant it reads
first (`Script.absWith`, with strings as codes too, for whatever literals it names), no model whose variables hold
such values with strings as codes (`AbstractSorted`). This says no
more than an unsat answer, because each value a model holds is one an SMT-LIB structure for the script holds:
- `vars`: each declared variable holds a value of its sort, its fields and its free slots' items included
  (`WellSorted`). The script reads no other variable.
- `selOther`: a selector on another constructor gives a value of its field's sort (`SelectorSorted`). A solver rejects a
  datatype whose field sort holds no value.
- `divZero`, `modZero`, `funs`: Ints of Ints by their types, as SMT-LIB leaves division by 0 and the declared
  functions `u0` and `u1`.
- strings: code points of SMT-LIB's domain only, and no surrogate, so the models are fewer, never more.
- `defs`: each shared definition holds its body's value, as its `define-fun` fixes it (`Defs.Sat`). An assertion, a
  term the encoding built, holds no reference, so it reads no definition (`NoModel.none`).
On such values `Term.denote` is the standard's meaning: Ints are unbounded, `div` and `mod` are Euclidean (Lean's `/`
and `%` on `Int`), `str.len` counts code points and `str.<` orders them lexicographically. Without `WellSorted` the
models would be more: a free slot's item could be a Bool at an Int field, which makes `(not (= x 0))` and
`(= (+ x 0) 0)` hold at once. The question's own script then has no model either (`Unsat.noModel`). The sorts hold
values, as SMT-LIB's do, so an unsat answer is never free: a script with no assertion is not unsat, and a sort with no
value cannot make a question unsat whatever it asks. `sorts_inhabited` proves the sorts of each question family's
scripts hold values: an input kind's step questions (`questions_sorts`), a commute target's (`commute_sorts`), a
response's (`resp_sorts`) and a search's cubes (`cube_sorts`). -/
structure Unsat (L : Layout) (q : TypedScript) : Prop where
  sorts : SortsInhabited L q.tys
  answered : NoModel q.script (VarsSorted L q) ∨
    ∃ lits s, q.script.absWith lits = some s ∧ NoModel s (AbstractSorted L q)

/-- A question's script is its context's with its assertions added. -/
theorem TypedScript.script_split (q : TypedScript) :
    q.script = { q.contextScript with asserts := q.contextScript.asserts ++ q.asserts } := rfl

/-- What search sends for a question, its context written once and its assertions after it
(`Script.sentPrefix`), is the text of its script, the one `Unsat` names. -/
theorem TypedScript.exact_text (q : TypedScript) (header lits : List String) :
    ((q.contextScript.sentPrefix header lits).exactAsk q.asserts).text () = q.script.text header := by
  rw [TypedScript.script_split]
  exact Tazuna.Smt.exact_text _ header lits q.asserts

/-- What search sends first for a question is the text of an abstract variant of what the solver reads for it, the
script `Unsat` names, with the literals the prefix names. -/
theorem TypedScript.abs_text {q : TypedScript} {header lits : List String} {a : AbstractPrefix} {k : Keyed}
    (h : (q.contextScript.sentPrefix header lits).absAsk q.asserts = some (a, k)) :
    ∃ s, q.script.absWith lits = some s ∧ k.text () = s.text header := by
  rw [TypedScript.script_split]
  exact Tazuna.Smt.abs_text h

/-- An unsat question has no model whose variables hold values of its types that is an SMT-LIB structure for its
declarations: such a model gives one of the abstract variant with strings as codes (`abs_model`). -/
theorem Unsat.noModel {L : Layout} {q : TypedScript} (h : Unsat L q) (M : Model)
    (hM : ∀ n (h : n < q.tys.length), VarSorted L q.tys[n] (M.vars n)) (hS : WellSorted q.datatypes q.vars M) :
    ∃ a ∈ q.script.asserts, ¬ Holds M a := by
  refine Classical.byContradiction fun hno => ?_
  have hall : ∀ a ∈ q.script.asserts, Holds M a := fun a ha => Classical.byContradiction fun hna => hno ⟨a, ha, hna⟩
  rcases h.answered with hn | ⟨_, s, hs, hn⟩
  · obtain ⟨a, ha, hna⟩ := hn.none M (fun _ => hM) hS
    exact hna (hall a ha)
  · obtain ⟨M₂, c, hv, hi, hS₂, hall₂⟩ := abs_model hs M hall hS
    obtain ⟨a, ha, hna⟩ := hn.none M₂ (fun _ => ⟨M, c, hM, fun n σ hn _ => hv n σ hn, hi⟩) hS₂
    exact hna (hall₂ a ha)

/-- An unsat question has no model whose variables hold values of the types it was built with that is an SMT-LIB
structure for every question built from the layout with those types, as the question is. -/
theorem Unsat.noModel_at {L : Layout} {q : TypedScript} (h : Unsat L q) {tys : List Ty} (ht : q.tys = tys)
    (hd : L.datatypes? = some q.datatypes) (hv : q.tys.mapM L.sort? = some q.vars) (M : Model)
    (hM : ∀ n (h : n < tys.length), VarSorted L tys[n] (M.vars n)) (hS : LayoutSorted L tys M) :
    ∃ a ∈ q.script.asserts, ¬ Holds M a := by
  subst ht; exact h.noModel M hM (hS _ _ hd hv)

section
variable {M : Model}

theorem holds_not (a : Term .bool) : Holds M (.not a) ↔ ¬ Holds M a := by
  simp [Holds, Term.denote, Val.toBool]

theorem holds_or (a b : Term .bool) : Holds M (.or a b) ↔ Holds M a ∨ Holds M b := by
  simp [Holds, Term.denote, Val.toBool]

theorem holds_anyT (ts : List (Term .bool)) : Holds M (anyT ts) ↔ ∃ t ∈ ts, Holds M t := by
  simp [Holds, anyT_denote, Val.toBool]

theorem holds_allT_rules (rules : List (String × Term .bool)) : Holds M (allT (rules.map (·.2))) ↔ brokenIn M rules = [] := by
  rw [brokenIn_nil]; simp [Holds, allT_denote, Val.toBool]

/-- A name `brokenIn` reports is a rule of that name whose holds term is false. -/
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

/-- A broken rule named `r` makes the question of its name true. -/
theorem brokenT_of_mem {rules : List (String × Term .bool)} {r : String} (h : r ∈ brokenIn M rules) :
    r ∈ ruleNames rules ∧ Holds M (brokenT r rules) := by
  obtain ⟨rule, hm, hb, rfl⟩ := mem_brokenIn h
  exact ⟨mem_ruleNames hm, holds_brokenT hm hb⟩

end

section
variable {L : Layout} {T : List TypeDecl} {M : Model} {r e : Ty}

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

/-- Where no instance's rule is broken, every instance's rules hold. -/
theorem instHold_of_nil : (ms : List (MachineV r e)) → (checks : PerMachine (fun _ => InstanceChecks) ms) →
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

/-- Where every instance's rules hold, no instance's rule is broken. -/
theorem nil_of_instHold : (ms : List (MachineV r e)) → (checks : PerMachine (fun _ => InstanceChecks) ms) →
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

/-- An instance rule broken at a step's end makes the question of its machine and name true. -/
theorem instBrokenT_of_mem : (ms : List (MachineV r e)) → (checks : PerMachine (fun _ => InstanceChecks) ms) →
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

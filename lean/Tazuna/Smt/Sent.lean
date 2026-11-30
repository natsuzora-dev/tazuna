import Tazuna.Smt.StrCode
import Tazuna.Smt.ScriptText

/-! What the solver reads for scripts that add goals to one script (`Script.sentPrefix`): prove's scripts, each the
empty prefix with all its assertions, and search's cubes, each a depth's shared prefix with its goal. The prefix is
read once: its text, its names as codes and its abstract variant's prefix. A goal is coded with the prefix's caches and
written after it, so the text the solver reads is the text of the whole script's `Script.sent` (`exact_text`) or of
its abstract variant (`abs_text`), the scripts `Unsat` names. -/

namespace Tazuna.Smt

/-- A script's text with the cache key its answer is kept under: the digest of exactly the parts that print the text
(`ScriptPrefix.extend`), so equal keys mean equal texts unless SHA-256 collides; built only here. -/
structure Keyed where
  private mk ::
  key : String
  /-- Printed only when the answer is not kept. -/
  text : Unit → String
  /-- The datatypes' numbers in the text, to read the answer back (`Answer.named`). -/
  names : DtNames

/-- The script written by `p`, keyed. -/
def ScriptPrefix.keyed (p : ScriptPrefix) : Keyed := ⟨p.digest, fun _ => p.parts.text, p.names⟩

/-- The script keyed; none as `Script.written`. -/
def Script.keyed (s : Script) (header : List String) : Option Keyed := (s.written header).map (·.keyed)

/-- The abstract variant's prefix of a script, for scripts that add goals to it: the variant's prefix written without
the literals' order, which follows the goals as in `Script.absWith`, the cache its terms were coded with, so a goal's
shared terms code to the prefix's objects, and the literals and their order. -/
structure AbsPrefix where
  pre : ScriptPrefix
  cache : SCodeCache
  lits : List String
  order : List Term

/-- The declarations of the abstract variant of `s` with the literals `lits` (`Script.absWith`). -/
def Script.absBase (s : Script) (lits : List String) : Script :=
  ⟨s.datatypes.map Datatype.code, s.vars.map Srt.code ++ lits.map (fun _ => Srt.int), [2, 1], [],
    List.range (s.vars.length + lits.length)⟩

/-- The abstract variant's prefix of `s` with the literals `lits`, as `Script.absWith lits` builds the variant of `s`
with goals added. -/
def Script.absPrefix (s : Script) (header lits : List String) : Option AbsPrefix := do
  guard s.funs.isEmpty
  guard (s.hasStrings lits)
  let base := s.vars.length
  let (ps, cache) := Term.scodesC s.datatypes s.vars (litVar lits base) s.asserts {}
  let ps ← ps
  guard (ps.all (·.2 == .bool))
  let pre ← ((s.absBase lits).start header).extend (ps.map (·.1))
  pure ⟨pre, cache, lits, litOrder lits base⟩

/-- What the solver reads for scripts that add goals to one script: its assertions with names as codes and the
cache they were coded with, `d` being the id datatype, where they code; the prefix written with names as codes; the
prefix written as it is, read only for goals that have no codes; and the abstract variant's prefix of the prefix the
goals are read with (`Script.absPrefix`). -/
structure SentPrefix where
  coded : Option (Nat × List Term × CodeCache)
  codedText : Thunk (Option ScriptPrefix)
  exact : Thunk (Option ScriptPrefix)
  abs : Thunk (Option AbsPrefix)

/-- The script `s` with names as codes, from its coded assertions. -/
def Script.withCodes (s : Script) (d : Nat) (asserts : List Term) : Script :=
  { s with datatypes := s.datatypes.set d codedIdDatatype, asserts }

/-- The prefix of what the solver reads for `s` and goals added to it, `ids` being the id datatype if any, `lits` the
literals of its abstract variant. -/
def Script.sentPrefix (s : Script) (ids : Option Nat) (header lits : List String) : SentPrefix :=
  let coded := ids.bind fun d =>
    if s.datatypes[d]? == some idDatatype then
      match Term.codesC d s.asserts {} with
      | (some asserts, c) => some (d, asserts, c)
      | (none, _) => none
    else none
  let base := match coded with
    | some (d, asserts, _) => s.withCodes d asserts
    | none => s
  { coded
    codedText := Thunk.mk fun _ => (base.start header).extend base.asserts
    exact := Thunk.mk fun _ => (s.start header).extend s.asserts
    abs := Thunk.mk fun _ => base.absPrefix header lits }

/-- The written prefix the solver reads `goals` after, the goals as it reads them, and whether the abstract variant's
prefix is of that prefix: with names as codes where the prefix and the goals both code, else as they are. -/
def SentPrefix.sent (p : SentPrefix) (goals : List Term) : Option (ScriptPrefix × List Term × Bool) :=
  match p.coded with
  | some (d, _, c) =>
    match (Term.codesC d goals c).1 with
    | some gs => p.codedText.get.map (·, gs, true)
    | none => p.exact.get.map (·, goals, false)
  | none => p.exact.get.map (·, goals, true)

/-- What the solver reads exactly for the prefix's script with `goals` added, keyed. -/
def SentPrefix.exactAsk (p : SentPrefix) (goals : List Term) : Option Keyed := do
  let (q, gs, _) ← p.sent goals
  pure (← q.extend gs).keyed

/-- The exact script with `fixes` added after the goals, keyed: a model of the abstract variant to confirm. -/
def SentPrefix.fixedAsk (p : SentPrefix) (goals fixes : List Term) : Option Keyed := do
  let (q, gs, _) ← p.sent goals
  pure (← q.extend (gs ++ fixes)).keyed

/-- The abstract variant of what the solver reads exactly, with its prefix, keyed; none where the prefix has none or
a goal has no variant (a literal not among the prefix's has none). -/
def SentPrefix.absAsk (p : SentPrefix) (goals : List Term) : Option (AbsPrefix × Keyed) := do
  let (q, gs, coded) ← p.sent goals
  guard coded
  let a ← p.abs.get
  let ps ← (Term.scodesC q.script.datatypes q.script.vars (litVar a.lits q.script.vars.length) gs a.cache).1
  guard (ps.all (·.2 == .bool))
  pure (a, (← a.pre.extend (ps.map (·.1) ++ a.order)).keyed)

/-! What is sent is the text of what `Unsat` names. -/

theorem Term.codesC_append (d : Nat) : (as bs : List Term) → (c : CodeCache) →
    Term.codesC d (as ++ bs) c = ((do pure ((← (Term.codesC d as c).1) ++ (← (Term.codesC d bs (Term.codesC d as c).2).1))),
      (Term.codesC d bs (Term.codesC d as c).2).2)
  | [], bs, c => by
    simp only [List.nil_append, Term.codesC]
    rcases Term.codesC d bs c with ⟨x, c'⟩
    cases x <;> rfl
  | a :: as, bs, c => by
    simp only [List.cons_append, Term.codesC, Term.codesC_append d as bs]
    cases (a.codeC d c).1 <;> cases (Term.codesC d as (a.codeC d c).2).1 <;>
      cases (Term.codesC d bs (Term.codesC d as (a.codeC d c).2).2).1 <;> rfl

section
variable (dts : List Datatype) (vars : List Srt) (lit : String → Option Nat)

theorem Term.scodesC_append : (as bs : List Term) → (c : SCodeCache) →
    Term.scodesC dts vars lit (as ++ bs) c =
      ((do pure ((← (Term.scodesC dts vars lit as c).1) ++
        (← (Term.scodesC dts vars lit bs (Term.scodesC dts vars lit as c).2).1))),
      (Term.scodesC dts vars lit bs (Term.scodesC dts vars lit as c).2).2)
  | [], bs, c => by
    simp only [List.nil_append, Term.scodesC]
    rcases Term.scodesC dts vars lit bs c with ⟨x, c'⟩
    cases x <;> rfl
  | a :: as, bs, c => by
    simp only [List.cons_append, Term.scodesC, Term.scodesC_append as bs]
    cases (a.scodeC dts vars lit c).1 <;> cases (Term.scodesC dts vars lit as (a.scodeC dts vars lit c).2).1 <;>
      cases (Term.scodesC dts vars lit bs (Term.scodesC dts vars lit as (a.scodeC dts vars lit c).2).2).1 <;> rfl

end

/-- A script's declarations do not depend on its assertions. -/
theorem Script.start_asserts (s : Script) (a : List Term) (header : List String) :
    ({ s with asserts := a } : Script).start header = s.start header := rfl

/-- Writing a script's prefix and then goals after it writes the whole script's text. -/
theorem start_extend_append {s : Script} {header : List String} {as bs : List Term} {p1 p2 : ScriptPrefix}
    (h1 : (s.start header).extend as = some p1) (h2 : p1.extend bs = some p2) :
    Script.text { s with asserts := as ++ bs } header = some p2.parts.text := by
  simp only [Script.text, Script.written, Script.start_asserts, ShareCommon.shareCommon',
    ScriptPrefix.extend_append h1 h2, Option.map_some]

/-- The whole script's `Script.sent`, by what its prefix's assertions and its goals code to. -/
theorem sent_append (s : Script) (ids : Option Nat) (goals : List Term) :
    Script.sent ids { s with asserts := s.asserts ++ goals } =
      match (s.sentPrefix ids [] []).coded with
      | some (d, as, c) => match (Term.codesC d goals c).1 with
        | some gs => { s.withCodes d as with asserts := as ++ gs }
        | none => { s with asserts := s.asserts ++ goals }
      | none => { s with asserts := s.asserts ++ goals } := by
  simp only [Script.sent, Script.sentPrefix, ShareCommon.shareCommon']
  cases ids with
  | none => rfl
  | some d =>
    simp only [Option.bind_some, Script.code, guard]
    by_cases hdt : (s.datatypes[d]? == some idDatatype) = true
    · simp only [hdt, ite_true]
      rw [Term.codesC_append]
      rcases hc : Term.codesC d s.asserts {} with ⟨oa, c⟩
      cases oa with
      | none => simp
      | some as =>
        simp only
        rcases hg : Term.codesC d goals c with ⟨og, c2⟩
        cases og <;> simp [Script.withCodes]
    · simp [hdt, show (failure : Option Unit) = none from rfl]

/-- What the solver reads exactly for a script with goals added (`SentPrefix.exactAsk`) is the text of the whole
script's `Script.sent`. -/
theorem exact_text {s : Script} {ids : Option Nat} {header lits : List String} {goals : List Term} {k : Keyed}
    (h : (s.sentPrefix ids header lits).exactAsk goals = some k) :
    some (k.text ()) = Script.text (Script.sent ids { s with asserts := s.asserts ++ goals }) header := by
  unfold SentPrefix.exactAsk at h
  rw [sent_append]
  cases hs : (s.sentPrefix ids header lits).sent goals with
  | none => simp [hs] at h
  | some r =>
    obtain ⟨q, gs, fl⟩ := r
    cases he : q.extend gs with
    | none => simp [hs, he] at h
    | some p2 =>
      simp only [hs, he, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
      subst h
      have hc : (s.sentPrefix ids [] []).coded = (s.sentPrefix ids header lits).coded := rfl
      rw [hc]
      unfold SentPrefix.sent at hs
      split at hs
      · rename_i d as c hco
        split at hs
        · rename_i gs' hg
          obtain ⟨q', hq, he'⟩ := Option.map_eq_some_iff.1 hs
          cases he'
          simp only [Script.sentPrefix] at hq hco
          rw [hco] at hq
          exact (start_extend_append hq he).symm
        · rename_i hg
          obtain ⟨q', hq, he'⟩ := Option.map_eq_some_iff.1 hs
          cases he'
          exact (start_extend_append hq he).symm
      · rename_i hco
        obtain ⟨q', hq, he'⟩ := Option.map_eq_some_iff.1 hs
        cases he'
        exact (start_extend_append hq he).symm

/-- Where the abstract variant's prefix is of the prefix the goals are read with, that prefix writes some script `B`
whose abstract prefix it is, and the whole script's `Script.sent` is `B` with the goals as read. -/
theorem sent_base {s : Script} {ids : Option Nat} {header lits : List String} {goals gs : List Term} {q : ScriptPrefix}
    (h : (s.sentPrefix ids header lits).sent goals = some (q, gs, true)) :
    ∃ B : Script, (B.start header).extend B.asserts = some q ∧
      (s.sentPrefix ids header lits).abs.get = B.absPrefix header lits ∧
      Script.sent ids { s with asserts := s.asserts ++ goals } = { B with asserts := B.asserts ++ gs } := by
  rw [sent_append]
  have hc : (s.sentPrefix ids [] []).coded = (s.sentPrefix ids header lits).coded := rfl
  rw [hc]
  unfold SentPrefix.sent at h
  split at h
  · rename_i d as c hco
    split at h
    · rename_i gs' hg
      obtain ⟨q', hq, he'⟩ := Option.map_eq_some_iff.1 h
      cases he'
      simp only [Script.sentPrefix] at hq hco ⊢
      rw [hco] at hq ⊢
      exact ⟨_, hq, rfl, rfl⟩
    · obtain ⟨q', hq, he'⟩ := Option.map_eq_some_iff.1 h
      cases he'
  · rename_i hco
    obtain ⟨q', hq, he'⟩ := Option.map_eq_some_iff.1 h
    cases he'
    simp only [Script.sentPrefix] at hq hco ⊢
    rw [hco]
    exact ⟨_, hq, rfl, rfl⟩

theorem SentPrefix.absAsk_some {p : SentPrefix} {goals : List Term} {a : AbsPrefix} {k : Keyed}
    (h : p.absAsk goals = some (a, k)) :
    ∃ q gs ps p3, p.sent goals = some (q, gs, true) ∧ p.abs.get = some a ∧
      (Term.scodesC q.script.datatypes q.script.vars (litVar a.lits q.script.vars.length) gs a.cache).1 = some ps ∧
      (ps.all fun x => x.2 == Srt.bool) = true ∧ a.pre.extend (ps.map (·.1) ++ a.order) = some p3 ∧ k = p3.keyed := by
  unfold SentPrefix.absAsk at h
  rcases hs : p.sent goals with _ | ⟨q, gs, fl⟩
  · simp [hs] at h
  cases fl
  · simp [hs, guard, show (failure : Option Unit) = none from rfl] at h
  rcases ha : p.abs.get with _ | a'
  · simp [hs, guard, ha] at h
  rcases hp : (Term.scodesC q.script.datatypes q.script.vars (litVar a'.lits q.script.vars.length) gs a'.cache).1
    with _ | ps
  · simp [hs, guard, ha, hp] at h
  by_cases hb : (ps.all fun x => x.2 == Srt.bool) = true
  case neg => simp [hs, guard, ha, hp, hb, show (failure : Option Unit) = none from rfl] at h
  rcases he : a'.pre.extend (ps.map (·.1) ++ a'.order) with _ | p3
  · simp [hs, guard, ha, hp, hb, he] at h
  simp only [hs, guard, ha, hp, hb, he, ite_true, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨q, gs, ps, p3, rfl, rfl, hp, hb, he, rfl⟩

theorem Script.absPrefix_some {s : Script} {header lits : List String} {a : AbsPrefix}
    (h : s.absPrefix header lits = some a) :
    ∃ ps, s.funs.isEmpty = true ∧ s.hasStrings lits = true ∧
      (Term.scodesC s.datatypes s.vars (litVar lits s.vars.length) s.asserts {}).1 = some ps ∧
      (ps.all fun x => x.2 == Srt.bool) = true ∧ ((s.absBase lits).start header).extend (ps.map (·.1)) = some a.pre ∧
      a.cache = (Term.scodesC s.datatypes s.vars (litVar lits s.vars.length) s.asserts {}).2 ∧ a.lits = lits ∧
      a.order = litOrder lits s.vars.length := by
  unfold Script.absPrefix at h
  by_cases h1 : s.funs.isEmpty = true
  case neg => simp [h1, guard, show (failure : Option Unit) = none from rfl] at h
  by_cases h2 : s.hasStrings lits = true
  case neg => simp [h1, h2, guard, show (failure : Option Unit) = none from rfl] at h
  rcases hp : Term.scodesC s.datatypes s.vars (litVar lits s.vars.length) s.asserts {} with ⟨_ | ps, cache⟩
  · simp [h1, h2, guard, hp] at h
  by_cases h3 : (ps.all fun x => x.2 == Srt.bool) = true
  case neg => simp [h1, h2, guard, hp, h3, show (failure : Option Unit) = none from rfl] at h
  rcases hpre : ((s.absBase lits).start header).extend (ps.map (·.1)) with _ | pre
  · simp [h1, h2, guard, hp, h3, hpre] at h
  simp only [h1, h2, guard, hp, h3, hpre, ite_true, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
    Option.some.injEq] at h
  subst h
  exact ⟨ps, h1, h2, rfl, h3, hpre, rfl, rfl, rfl⟩

/-- What the solver reads first for a script with goals added (`SentPrefix.absAsk`) is the text of the abstract
variant, with the prefix's literals, of the whole script's `Script.sent`. -/
theorem abs_text {s : Script} {ids : Option Nat} {header lits : List String} {goals : List Term} {a : AbsPrefix}
    {k : Keyed} (h : (s.sentPrefix ids header lits).absAsk goals = some (a, k)) :
    ∃ v, (Script.sent ids { s with asserts := s.asserts ++ goals }).absWith lits = some v ∧
      some (k.text ()) = Script.text v header := by
  obtain ⟨q, gs, ps2, p3, hs, ha, hp2, h4, hp3, rfl⟩ := SentPrefix.absAsk_some h
  obtain ⟨B, hq, habs, hsent⟩ := sent_base hs
  rw [habs] at ha
  obtain ⟨ps1, h1, h2, hp1, h3, hpre, hcache, hlits, horder⟩ := Script.absPrefix_some ha
  have hqe := ScriptPrefix.extend_script hq
  have hd : q.script.datatypes = B.datatypes := by rw [hqe]; rfl
  have hv : q.script.vars = B.vars := by rw [hqe]; rfl
  rw [hsent]
  rw [hd, hv, hcache, hlits] at hp2
  rw [horder] at hp3
  refine ⟨{ B.absBase lits with asserts := (ps1 ++ ps2).map (·.1) ++ litOrder lits B.vars.length }, ?_, ?_⟩
  · unfold Script.absWith
    simp only [guard, h1, ite_true, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
    rw [show ({ B with asserts := B.asserts ++ gs } : Script).hasStrings lits = B.hasStrings lits from rfl, h2]
    simp only [ite_true, Option.bind_some]
    rw [Term.scodesC_append, hp1]
    simp [hp2, List.all_append, h3, h4, Script.absBase]
  · have ht := start_extend_append hpre hp3
    simp only [ScriptPrefix.keyed]
    rw [← ht]
    simp [Script.absBase, List.map_append, List.append_assoc]

/-- A whole script sent as the empty prefix with all its assertions (`Solver.runCached`) is sent as its text. -/
theorem whole_exact_text {e : Script} {header lits : List String} {k : Keyed}
    (h : (({ e with asserts := [] } : Script).sentPrefix none header lits).exactAsk e.asserts = some k) :
    some (k.text ()) = e.text header := exact_text h

/-- A whole script's abstract variant, sent as the empty prefix with all its assertions, is sent as its text. -/
theorem whole_abs_text {e : Script} {header lits : List String} {a : AbsPrefix} {k : Keyed}
    (h : (({ e with asserts := [] } : Script).sentPrefix none header lits).absAsk e.asserts = some (a, k)) :
    ∃ v, e.absWith lits = some v ∧ some (k.text ()) = Script.text v header := abs_text h

end Tazuna.Smt

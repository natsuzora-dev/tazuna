import Tazuna.Smt.StrCode
import Tazuna.Smt.ScriptText

/-! What the solver reads for scripts that add goals to one script (`Script.sentPrefix`): prove's scripts, each the
empty prefix with all its assertions, and search's cubes, each a depth's shared prefix with its goal. The prefix is
read once: its text and its abstract variant's prefix. A goal is coded with the prefix's cache and written after it,
so the text the solver reads is the text of the whole script (`exact_text`) or of its abstract variant (`abs_text`),
the scripts `Unsat` names. -/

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
  /-- The variables whose values the text asks for (`Script.shows`), which a sat answer must name. -/
  shows : List Nat
  utf8Bytes : Nat

/-- The script written by `p`, keyed. -/
def ScriptPrefix.keyed (p : ScriptPrefix) : Keyed :=
  ⟨p.digest, fun _ => p.parts.text, p.names, p.script.shows, p.parts.head.utf8ByteSize + p.parts.body.utf8ByteSize + p.parts.tail.utf8ByteSize⟩

/-- The script keyed. -/
def Script.keyed (s : Script) (header : List String) : Keyed := (s.written header).keyed

/-- The abstract variant's prefix of a script, for scripts that add goals to it: the variant's prefix written without
the literals' order, which follows the goals as in `Script.absWith`, the cache its terms were coded with, so a goal's
shared terms code to the prefix's objects, and the literals and their order. -/
structure AbsPrefix where
  pre : ScriptPrefix
  cache : SCodeCache
  lits : List String
  order : List (TTerm .bool)

/-- The declarations of the abstract variant of `s` with the literals `lits` (`Script.absWith`). -/
def Script.absBase (s : Script) (lits : List String) : Script :=
  ⟨s.datatypes.map Datatype.code, s.vars.map SmtSort.code ++ lits.map (fun _ => SmtSort.int), UFn.arities, [],
    List.range (s.vars.length + lits.length)⟩

/-- The abstract variant's prefix of `s` with the literals `lits`, as `Script.absWith lits` builds the variant of `s`
with goals added. -/
def Script.absPrefix (s : Script) (header lits : List String) : Option AbsPrefix := do
  guard s.funs.isEmpty
  guard (s.hasStrings lits)
  let base := s.vars.length
  let (ps, cache) := Term.scodesC s.datatypes s.vars (litVar lits base) (s.asserts.map TTerm.raw) {}
  let ps ← ps
  guard (ps.all (·.2 == .bool))
  pure ⟨((s.absBase lits).start header).extend (ps.map codedBool), cache, lits, litOrder lits base⟩

/-- The script with its assertions merged into one object per equal subterm (`shareCommon'`, the identity on values),
as in `Script.written`: the abstract variant (`Script.absWith`) finds a shared term it already coded by `Term.same`,
which answers at once for one object but compares two copies as trees, in time exponential in how deeply shared terms
nest. -/
def Script.shared (s : Script) : Script := { s with asserts := ShareCommon.shareCommon' s.asserts }

/-- What the solver reads for scripts that add goals to one script: the prefix written as it is, and the abstract
variant's prefix (`Script.absPrefix`). -/
structure SentPrefix where
  exact : Thunk ScriptPrefix
  abs : Thunk (Option AbsPrefix)

/-- The prefix of what the solver reads for `s` and goals added to it, `lits` the literals of its abstract variant. -/
def Script.sentPrefix (s : Script) (header lits : List String) : SentPrefix :=
  { exact := Thunk.mk fun _ => (s.start header).extend s.asserts
    abs := Thunk.mk fun _ => s.absPrefix header lits }

/-- What the solver reads exactly for the prefix's script with `goals` added, keyed. -/
def SentPrefix.exactAsk (p : SentPrefix) (goals : List (TTerm .bool)) : Keyed := (p.exact.get.extend goals).keyed

/-- The exact script with `fixes` added after the goals, keyed: a model of the abstract variant to confirm. -/
def SentPrefix.fixedAsk (p : SentPrefix) (goals fixes : List (TTerm .bool)) : Keyed :=
  (p.exact.get.extend (goals ++ fixes)).keyed

/-- The abstract variant of what the solver reads exactly, with its prefix, keyed; none where the prefix has none or
a goal has no variant (a literal not among the prefix's has none). -/
def SentPrefix.absAsk (p : SentPrefix) (goals : List (TTerm .bool)) : Option (AbsPrefix × Keyed) := do
  let q := p.exact.get
  let a ← p.abs.get
  let ps ← (Term.scodesC q.script.datatypes q.script.vars (litVar a.lits q.script.vars.length) (goals.map TTerm.raw) a.cache).1
  guard (ps.all (·.2 == .bool))
  pure (a, (a.pre.extend (ps.map codedBool ++ a.order)).keyed)

/-! What is sent is the text of what `Unsat` names. -/

section
variable (dts : List Datatype) (vars : List SmtSort) (lit : String → Option Nat)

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
theorem Script.start_asserts (s : Script) (a : List (TTerm .bool)) (header : List String) :
    ({ s with asserts := a } : Script).start header = s.start header := rfl

/-- Writing a script's prefix and then goals after it writes the whole script's text. -/
theorem start_extend_append (s : Script) (header : List String) (as bs : List (TTerm .bool)) :
    Script.text { s with asserts := as ++ bs } header = (((s.start header).extend as).extend bs).parts.text := by
  simp only [Script.text, Script.written, Script.start_asserts, ShareCommon.shareCommon', ScriptPrefix.extend_append]

/-- What the solver reads exactly for a script with goals added (`SentPrefix.exactAsk`) is the text of the whole
script. -/
theorem exact_text (s : Script) (header lits : List String) (goals : List (TTerm .bool)) :
    ((s.sentPrefix header lits).exactAsk goals).text () = Script.text { s with asserts := s.asserts ++ goals } header :=
  (start_extend_append s header s.asserts goals).symm

theorem SentPrefix.absAsk_some {p : SentPrefix} {goals : List (TTerm .bool)} {a : AbsPrefix} {k : Keyed}
    (h : p.absAsk goals = some (a, k)) :
    ∃ ps, p.abs.get = some a ∧
      (Term.scodesC p.exact.get.script.datatypes p.exact.get.script.vars (litVar a.lits p.exact.get.script.vars.length)
        (goals.map TTerm.raw) a.cache).1 = some ps ∧
      (ps.all fun x => x.2 == SmtSort.bool) = true ∧ k = (a.pre.extend (ps.map codedBool ++ a.order)).keyed := by
  unfold SentPrefix.absAsk at h
  rcases ha : p.abs.get with _ | a'
  · simp [ha] at h
  rcases hp : (Term.scodesC p.exact.get.script.datatypes p.exact.get.script.vars
      (litVar a'.lits p.exact.get.script.vars.length) (goals.map TTerm.raw) a'.cache).1 with _ | ps
  · simp [guard, ha, hp] at h
  by_cases hb : (ps.all fun x => x.2 == SmtSort.bool) = true
  case neg => simp [guard, ha, hp, hb, show (failure : Option Unit) = none from rfl] at h
  simp only [guard, ha, hp, hb, ite_true, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨ps, rfl, hp, hb, rfl⟩

theorem Script.absPrefix_some {s : Script} {header lits : List String} {a : AbsPrefix}
    (h : s.absPrefix header lits = some a) :
    ∃ ps, s.funs.isEmpty = true ∧ s.hasStrings lits = true ∧
      (Term.scodesC s.datatypes s.vars (litVar lits s.vars.length) (s.asserts.map TTerm.raw) {}).1 = some ps ∧
      (ps.all fun x => x.2 == SmtSort.bool) = true ∧ a.pre = ((s.absBase lits).start header).extend (ps.map codedBool) ∧
      a.cache = (Term.scodesC s.datatypes s.vars (litVar lits s.vars.length) (s.asserts.map TTerm.raw) {}).2 ∧
      a.lits = lits ∧ a.order = litOrder lits s.vars.length := by
  unfold Script.absPrefix at h
  by_cases h1 : s.funs.isEmpty = true
  case neg => simp [h1, guard, show (failure : Option Unit) = none from rfl] at h
  by_cases h2 : s.hasStrings lits = true
  case neg => simp [h1, h2, guard, show (failure : Option Unit) = none from rfl] at h
  rcases hp : Term.scodesC s.datatypes s.vars (litVar lits s.vars.length) (s.asserts.map TTerm.raw) {} with ⟨_ | ps, cache⟩
  · simp [h1, h2, guard, hp] at h
  by_cases h3 : (ps.all fun x => x.2 == SmtSort.bool) = true
  case neg => simp [h1, h2, guard, hp, h3, show (failure : Option Unit) = none from rfl] at h
  simp only [h1, h2, guard, hp, h3, ite_true, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
    Option.some.injEq] at h
  subst h
  exact ⟨ps, h1, h2, rfl, h3, rfl, rfl, rfl, rfl⟩

/-- What the solver reads first for a script with goals added (`SentPrefix.absAsk`) is the text of the abstract
variant, with the prefix's literals, of the whole script. -/
theorem abs_text {s : Script} {header lits : List String} {goals : List (TTerm .bool)} {a : AbsPrefix}
    {k : Keyed} (h : (s.sentPrefix header lits).absAsk goals = some (a, k)) :
    ∃ v, ({ s with asserts := s.asserts ++ goals } : Script).absWith lits = some v ∧
      k.text () = Script.text v header := by
  obtain ⟨ps2, ha, hp2, h4, rfl⟩ := SentPrefix.absAsk_some h
  have ha : s.absPrefix header lits = some a := ha
  obtain ⟨ps1, h1, h2, hp1, h3, hpre, hcache, hlits, horder⟩ := Script.absPrefix_some ha
  have hqe := ScriptPrefix.extend_script (s.start header) s.asserts
  have hd : ((s.sentPrefix header lits).exact.get).script.datatypes = s.datatypes := by
    show ((s.start header).extend s.asserts).script.datatypes = _; rw [hqe]; rfl
  have hv : ((s.sentPrefix header lits).exact.get).script.vars = s.vars := by
    show ((s.start header).extend s.asserts).script.vars = _; rw [hqe]; rfl
  rw [hd, hv, hcache, hlits] at hp2
  refine ⟨{ s.absBase lits with asserts := (ps1 ++ ps2).map codedBool ++ litOrder lits s.vars.length }, ?_, ?_⟩
  · unfold Script.absWith
    simp only [guard, h1, ite_true, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
    rw [show ({ s with asserts := s.asserts ++ goals } : Script).hasStrings lits = s.hasStrings lits from rfl, h2]
    simp only [ite_true, Option.bind_some]
    rw [List.map_append, Term.scodesC_append, hp1]
    simp [hp2, List.all_append, h3, h4, Script.absBase]
  · simp only [ScriptPrefix.keyed, hpre, horder, ← ScriptPrefix.extend_append, Script.text, Script.written,
      ShareCommon.shareCommon', List.map_append, List.append_assoc]
    rfl

/-- A whole script sent as the empty prefix with all its assertions (`Solver.runCached`) is sent as its text. -/
theorem whole_exact_text (e : Script) (header lits : List String) :
    ((({ e with asserts := [] } : Script).sentPrefix header lits).exactAsk e.asserts).text () = e.text header :=
  exact_text _ header lits e.asserts

/-- A whole script's abstract variant, sent as the empty prefix with all its assertions, is sent as its text. -/
theorem whole_abs_text {e : Script} {header lits : List String} {a : AbsPrefix} {k : Keyed}
    (h : (({ e with asserts := [] } : Script).sentPrefix header lits).absAsk e.asserts = some (a, k)) :
    ∃ v, e.absWith lits = some v ∧ k.text () = Script.text v header := abs_text h

end Tazuna.Smt

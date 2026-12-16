import Tazuna.Smt.StrCode
import Tazuna.Smt.ScriptText

namespace Tazuna.Smt

structure Keyed where
  private mk ::
  key : String
  text : Unit → String
  names : DatatypeNames
  shows : List Nat
  utf8Bytes : Nat

def ScriptPrefix.keyed (p : ScriptPrefix) : Keyed :=
  ⟨p.digest, fun _ => p.parts.text, p.names, p.script.shows, p.parts.head.utf8ByteSize + p.parts.body.utf8ByteSize + p.parts.tail.utf8ByteSize⟩

def Script.keyed (s : Script) (header : List String) : Keyed := (s.written header).keyed

structure AbstractPrefix where
  pre : ScriptPrefix
  cache : SCodeCache
  lits : List String
  order : List (Term .bool)

def Script.absPrefix (s : Script) (header lits : List String) : Option AbstractPrefix := do
  let (ps, cache) ← s.absParts lits
  pure ⟨((s.absBase lits).start header).extend ps, cache, lits, litOrder lits s.vars.length⟩

def Script.shared (s : Script) : Script := { s with asserts := ShareCommon.shareCommon' s.asserts }

structure SentPrefix where
  exact : Thunk ScriptPrefix
  abs : Thunk (Option AbstractPrefix)

def Script.sentPrefix (s : Script) (header lits : List String) : SentPrefix :=
  { exact := Thunk.mk fun _ => (s.start header).extend s.asserts
    abs := Thunk.mk fun _ => s.absPrefix header lits }

def SentPrefix.exactAsk (p : SentPrefix) (goals : List (Term .bool)) : Keyed := (p.exact.get.extend goals).keyed

def SentPrefix.fixedAsk (p : SentPrefix) (goals fixes : List (Term .bool)) : Keyed :=
  (p.exact.get.extend (goals ++ fixes)).keyed

def SentPrefix.absAsk (p : SentPrefix) (goals : List (Term .bool)) : Option (AbstractPrefix × Keyed) := do
  let q := p.exact.get
  let a ← p.abs.get
  let ps ← (Term.scodeAsserts q.script.datatypes q.script.vars (litVar a.lits q.script.vars.length) goals a.cache).1
  pure (a, (a.pre.extend (ps ++ a.order)).keyed)

section
variable (dts : List Datatype) (vars : List SmtSort) (lit : String → Option Nat)

theorem Term.scodeAsserts_append : (as bs : List (Term .bool)) → (c : SCodeCache) →
    Term.scodeAsserts dts vars lit (as ++ bs) c =
      ((do pure ((← (Term.scodeAsserts dts vars lit as c).1) ++
        (← (Term.scodeAsserts dts vars lit bs (Term.scodeAsserts dts vars lit as c).2).1))),
      (Term.scodeAsserts dts vars lit bs (Term.scodeAsserts dts vars lit as c).2).2)
  | [], bs, c => by
    simp only [List.nil_append, Term.scodeAsserts]
    rcases Term.scodeAsserts dts vars lit bs c with ⟨x, c'⟩
    cases x <;> rfl
  | a :: as, bs, c => by
    simp only [List.cons_append, Term.scodeAsserts, Term.scodeAsserts_append as bs]
    cases (a.scodeC dts vars lit [] c).1 <;> cases (Term.scodeAsserts dts vars lit as (a.scodeC dts vars lit [] c).2).1 <;>
      cases (Term.scodeAsserts dts vars lit bs (Term.scodeAsserts dts vars lit as (a.scodeC dts vars lit [] c).2).2).1 <;> rfl

end

theorem Script.start_asserts (s : Script) (a : List (Term .bool)) (header : List String) :
    ({ s with asserts := a } : Script).start header = s.start header := rfl

theorem start_extend_append (s : Script) (header : List String) (as bs : List (Term .bool)) :
    Script.text { s with asserts := as ++ bs } header = (((s.start header).extend as).extend bs).parts.text := by
  simp only [Script.text, Script.written, Script.start_asserts, ShareCommon.shareCommon', ScriptPrefix.extend_append]

theorem exact_text (s : Script) (header lits : List String) (goals : List (Term .bool)) :
    ((s.sentPrefix header lits).exactAsk goals).text () = Script.text { s with asserts := s.asserts ++ goals } header :=
  (start_extend_append s header s.asserts goals).symm

theorem SentPrefix.absAsk_some {p : SentPrefix} {goals : List (Term .bool)} {a : AbstractPrefix} {k : Keyed}
    (h : p.absAsk goals = some (a, k)) :
    ∃ ps, p.abs.get = some a ∧
      (Term.scodeAsserts p.exact.get.script.datatypes p.exact.get.script.vars
        (litVar a.lits p.exact.get.script.vars.length) goals a.cache).1 = some ps ∧
      k = (a.pre.extend (ps ++ a.order)).keyed := by
  unfold SentPrefix.absAsk at h
  rcases ha : p.abs.get with _ | a'
  · simp [ha] at h
  rcases hp : (Term.scodeAsserts p.exact.get.script.datatypes p.exact.get.script.vars
      (litVar a'.lits p.exact.get.script.vars.length) goals a'.cache).1 with _ | ps
  · simp [ha, hp] at h
  simp only [ha, hp, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨ps, rfl, hp, rfl⟩

theorem Script.absPrefix_some {s : Script} {header lits : List String} {a : AbstractPrefix}
    (h : s.absPrefix header lits = some a) :
    ∃ ps, s.abstract = false ∧ s.hasStrings lits = true ∧
      (Term.scodeAsserts s.datatypes s.vars (litVar lits s.vars.length) s.asserts {}).1 = some ps ∧
      a.pre = ((s.absBase lits).start header).extend ps ∧
      a.cache = (Term.scodeAsserts s.datatypes s.vars (litVar lits s.vars.length) s.asserts {}).2 ∧
      a.lits = lits ∧ a.order = litOrder lits s.vars.length := by
  unfold Script.absPrefix at h
  rcases hp : s.absParts lits with _ | ⟨ps, cache⟩
  · simp [hp] at h
  simp only [hp, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
  obtain ⟨h1, h2, he⟩ := Script.absParts_some hp
  subst h
  exact ⟨ps, h1, h2, by rw [he], rfl, by rw [he], rfl, rfl⟩

theorem abs_text {s : Script} {header lits : List String} {goals : List (Term .bool)} {a : AbstractPrefix}
    {k : Keyed} (h : (s.sentPrefix header lits).absAsk goals = some (a, k)) :
    ∃ v, ({ s with asserts := s.asserts ++ goals } : Script).absWith lits = some v ∧
      k.text () = Script.text v header := by
  obtain ⟨ps2, ha, hp2, rfl⟩ := SentPrefix.absAsk_some h
  have ha : s.absPrefix header lits = some a := ha
  obtain ⟨ps1, h1, h2, hp1, hpre, hcache, hlits, horder⟩ := Script.absPrefix_some ha
  have hqe := ScriptPrefix.extend_script (s.start header) s.asserts
  have hd : ((s.sentPrefix header lits).exact.get).script.datatypes = s.datatypes := by
    show ((s.start header).extend s.asserts).script.datatypes = _; rw [hqe]; rfl
  have hv : ((s.sentPrefix header lits).exact.get).script.vars = s.vars := by
    show ((s.start header).extend s.asserts).script.vars = _; rw [hqe]; rfl
  rw [hd, hv, hcache, hlits] at hp2
  refine ⟨{ s.absBase lits with asserts := (ps1 ++ ps2) ++ litOrder lits s.vars.length }, ?_, ?_⟩
  · unfold Script.absWith Script.absParts
    rw [show ({ s with asserts := s.asserts ++ goals } : Script).hasStrings lits = s.hasStrings lits from rfl]
    simp only [guard, h1, h2, Bool.not_false, ite_true, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
    rw [Term.scodeAsserts_append, hp1, hp2]
    simp [Script.absBase]
  · simp only [ScriptPrefix.keyed, hpre, horder, ← ScriptPrefix.extend_append, Script.text, Script.written, ShareCommon.shareCommon', List.append_assoc]
    rfl

theorem whole_exact_text (e : Script) (header lits : List String) :
    ((({ e with asserts := [] } : Script).sentPrefix header lits).exactAsk e.asserts).text () = e.text header :=
  exact_text _ header lits e.asserts

theorem whole_abs_text {e : Script} {header lits : List String} {a : AbstractPrefix} {k : Keyed}
    (h : (({ e with asserts := [] } : Script).sentPrefix header lits).absAsk e.asserts = some (a, k)) :
    ∃ v, e.absWith lits = some v ∧ k.text () = Script.text v header := abs_text h

end Tazuna.Smt

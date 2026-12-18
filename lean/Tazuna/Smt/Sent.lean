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

def TreeScript.keyed (s : TreeScript) (header : List String) : Keyed := (s.script.written header).keyed

/-- `p` with `goals` added, interned in a fork of its table. -/
def ScriptPrefix.ask (p : ScriptPrefix) (goals : List (Term .bool)) : ScriptPrefix :=
  let r := p.script.tab.fork.internAll goals
  (p.rebase r.1.1 ((TermTable.le_fork _).trans r.2.1)).extend r.1.2

structure AbstractPrefix where
  pre : ScriptPrefix
  cache : SCodeCache
  lits : List String
  order : List (Term .bool)

def TreeScript.absPrefix (s : TreeScript) (header lits : List String) : Option AbstractPrefix := do
  let (ps, cache) ← s.absParts lits
  pure ⟨({ s.absBase lits with asserts := ps } : TreeScript).script.written header, cache, lits, litOrder lits s.vars.length⟩

structure SentPrefix where
  exact : Thunk ScriptPrefix
  abs : Thunk (Option AbstractPrefix)

def TreeScript.sentPrefix (s : TreeScript) (header lits : List String) : SentPrefix :=
  { exact := Thunk.mk fun _ => s.script.written header
    abs := Thunk.mk fun _ => s.absPrefix header lits }

/-- A prefix that `n` questions share, kept to send them after it: its assertions and the questions' goals merged
together (`ShareCommon.shareCommon'`), so the bridge's memos find a goal's parts in the prefix by pointer; the literal
walk after the prefix; and the prefix as sent with its own literals. A question's literals are its whole script's, so
a question whose goals add a literal gets an abstract variant of its own; its exact prefix is the shared one. -/
structure SharedPrefix (n : Nat) where
  pre : TreeScript
  header : List String
  walk : LitWalk
  sent : SentPrefix
  /-- Each question's goals, merged with the prefix, in the questions' order. -/
  asks : Vector (List (Term .bool)) n

def TreeScript.sharedPrefix (s : TreeScript) (header : List String) (asks : List (List (Term .bool))) :
    SharedPrefix asks.length :=
  let merged := ShareCommon.shareCommon' (s.asserts, asks)
  let pre := { s with asserts := merged.1 }
  let walk := LitWalk.add ({}, {}) pre.asserts
  ⟨pre, header, walk, pre.sentPrefix header walk.lits, ⟨merged.2.toArray, by simp [merged, ShareCommon.shareCommon']⟩⟩

/-- The prefix that question `i` is asked after, with its whole script's literals, and its goals. -/
def SharedPrefix.sentFor {n : Nat} (p : SharedPrefix n) (i : Fin n) : SentPrefix × List (Term .bool) :=
  let gs := p.asks[i]
  let lits := (p.walk.add gs).lits
  (if lits = p.walk.lits then p.sent else { p.sent with abs := Thunk.mk fun _ => p.pre.absPrefix p.header lits }, gs)

/-- Sending question `i` after a shared prefix sends what its whole script's own prefix would. -/
theorem TreeScript.sentFor_eq (s : TreeScript) (header : List String) (asks : List (List (Term .bool)))
    (i : Fin asks.length) :
    (s.sharedPrefix header asks).sentFor i =
      (s.sentPrefix header ({ s with asserts := s.asserts ++ asks[i] } : TreeScript).lits, asks[i]) := by
  have e : ({ s with asserts := s.asserts ++ asks[i] } : TreeScript).lits =
      (LitWalk.add (LitWalk.add ({}, {}) s.asserts) asks[i]).lits := by
    simp only [TreeScript.lits, LitWalk.add, List.foldl_append]
  have hg : (s.sharedPrefix header asks).asks[i] = asks[i] := by
    simp [TreeScript.sharedPrefix, ShareCommon.shareCommon']
  unfold SharedPrefix.sentFor
  dsimp only
  rw [hg]
  split
  · rename_i h
    simp only [TreeScript.sharedPrefix, ShareCommon.shareCommon'] at h ⊢
    rw [e, h]
  · simp only [TreeScript.sharedPrefix, ShareCommon.shareCommon', e]
    rfl

def SentPrefix.exactAsk (p : SentPrefix) (goals : List (Term .bool)) : Keyed := (p.exact.get.ask goals).keyed

def SentPrefix.fixedAsk (p : SentPrefix) (goals fixes : List (Term .bool)) : Keyed :=
  (p.exact.get.ask (goals ++ fixes)).keyed

def SentPrefix.absAsk (p : SentPrefix) (goals : List (Term .bool)) : Option (AbstractPrefix × Keyed) := do
  let q := p.exact.get
  let a ← p.abs.get
  let ps ← (Term.scodeAsserts q.script.datatypes q.script.vars (litVar a.lits q.script.vars.length) goals a.cache).1
  pure (a, (a.pre.ask (ps ++ a.order)).keyed)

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

theorem ScriptPrefix.extend_tab (p : ScriptPrefix) (gs : List (Tm .bool)) : (p.extend gs).script.tab = p.script.tab := by
  rw [ScriptPrefix.extend_script]

/-- Asking `goals` of a written script prints what writing the script with them would. -/
theorem ScriptPrefix.ask_text (s : TreeScript) (header : List String) (goals : List (Term .bool)) :
    ((s.script.written header).ask goals).parts.text = ({ s with asserts := s.asserts ++ goals } : TreeScript).script.text header := by
  let A := TermTable.empty.internAll s.asserts
  let R := TermTable.empty.internAll (s.asserts ++ goals)
  let G := (s.script.written header).script.tab.fork.internAll goals
  have hm : R.1.2.map (R.1.1.unfold ·.id) = (s.asserts ++ goals).map fun a => ⟨.bool, a.strip⟩ := R.2.2.2
  have hta : (R.1.2.take s.asserts.length).map (R.1.1.unfold ·.id) = s.asserts.map fun a => ⟨.bool, a.strip⟩ := by
    rw [List.map_take, hm, List.map_append, List.take_left' (by simp)]
  have hdr : (R.1.2.drop s.asserts.length).map (R.1.1.unfold ·.id) = goals.map fun a => ⟨.bool, a.strip⟩ := by
    rw [List.map_drop, hm, List.map_append, List.drop_left' (by simp)]
  have hRlt : ∀ x ∈ R.1.2, x.id < R.1.1.size := R.2.2.1
  have hrel₁ : TermTable.Rels A.1.1 R.1.1 (A.1.2.map (·.id)) ((R.1.2.take s.asserts.length).map (·.id)) :=
    rels_ids A.2.2.1 (fun x hx => hRlt x (List.mem_of_mem_take hx)) (by rw [A.2.2.2, hta])
  have hle : (s.script.written header).script.tab.Le G.1.1 := (TermTable.le_fork _).trans G.2.1
  have hrel₂ : TermTable.Rels G.1.1 R.1.1 (G.1.2.map (·.id)) ((R.1.2.drop s.asserts.length).map (·.id)) :=
    rels_ids G.2.2.1 (fun x hx => hRlt x (List.mem_of_mem_drop hx)) (by rw [G.2.2.2, hdr])
  have h0 := PrefixRel.start (s₁ := s.script) (s₂ := ({ s with asserts := s.asserts ++ goals } : TreeScript).script)
    rfl rfl rfl rfl header
  have h1 := h0.extend A.1.2 (R.1.2.take s.asserts.length) hrel₁
  have h2 := h1.rebase G.1.1 hle
  have h3 := h2.extend G.1.2 (R.1.2.drop s.asserts.length) (by
    simp only [ScriptPrefix.extend_tab]; exact hrel₂)
  have e : ({ s with asserts := s.asserts ++ goals } : TreeScript).script.written header =
      (((({ s with asserts := s.asserts ++ goals } : TreeScript).script.start header).extend
        (R.1.2.take s.asserts.length)).extend (R.1.2.drop s.asserts.length)) := by
    rw [← ScriptPrefix.extend_append, List.take_append_drop]; rfl
  show ((s.script.written header).ask goals).parts.text =
    (({ s with asserts := s.asserts ++ goals } : TreeScript).script.written header).parts.text
  rw [e]
  unfold ScriptPrefix.ask Script.written
  exact h3.text

theorem exact_text (s : TreeScript) (header lits : List String) (goals : List (Term .bool)) :
    ((s.sentPrefix header lits).exactAsk goals).text () = ({ s with asserts := s.asserts ++ goals } : TreeScript).script.text header :=
  ScriptPrefix.ask_text s header goals

theorem SentPrefix.absAsk_some {p : SentPrefix} {goals : List (Term .bool)} {a : AbstractPrefix} {k : Keyed}
    (h : p.absAsk goals = some (a, k)) :
    ∃ ps, p.abs.get = some a ∧
      (Term.scodeAsserts p.exact.get.script.datatypes p.exact.get.script.vars
        (litVar a.lits p.exact.get.script.vars.length) goals a.cache).1 = some ps ∧
      k = (a.pre.ask (ps ++ a.order)).keyed := by
  unfold SentPrefix.absAsk at h
  rcases ha : p.abs.get with _ | a'
  · simp [ha] at h
  rcases hp : (Term.scodeAsserts p.exact.get.script.datatypes p.exact.get.script.vars
      (litVar a'.lits p.exact.get.script.vars.length) goals a'.cache).1 with _ | ps
  · simp [ha, hp] at h
  simp only [ha, hp, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨ps, rfl, hp, rfl⟩

theorem TreeScript.absPrefix_some {s : TreeScript} {header lits : List String} {a : AbstractPrefix}
    (h : s.absPrefix header lits = some a) :
    ∃ ps, s.abstract = false ∧ s.hasStrings lits = true ∧
      (Term.scodeAsserts s.datatypes s.vars (litVar lits s.vars.length) s.asserts {}).1 = some ps ∧
      a.pre = ({ s.absBase lits with asserts := ps } : TreeScript).script.written header ∧
      a.cache = (Term.scodeAsserts s.datatypes s.vars (litVar lits s.vars.length) s.asserts {}).2 ∧
      a.lits = lits ∧ a.order = litOrder lits s.vars.length := by
  unfold TreeScript.absPrefix at h
  rcases hp : s.absParts lits with _ | ⟨ps, cache⟩
  · simp [hp] at h
  simp only [hp, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
  obtain ⟨h1, h2, he⟩ := TreeScript.absParts_some hp
  subst h
  exact ⟨ps, h1, h2, by rw [he], rfl, by rw [he], rfl, rfl⟩

theorem abs_text {s : TreeScript} {header lits : List String} {goals : List (Term .bool)} {a : AbstractPrefix}
    {k : Keyed} (h : (s.sentPrefix header lits).absAsk goals = some (a, k)) :
    ∃ v, ({ s with asserts := s.asserts ++ goals } : TreeScript).absWith lits = some v ∧
      k.text () = v.script.text header := by
  obtain ⟨ps2, ha, hp2, rfl⟩ := SentPrefix.absAsk_some h
  have ha : s.absPrefix header lits = some a := ha
  obtain ⟨ps1, h1, h2, hp1, hpre, hcache, hlits, horder⟩ := TreeScript.absPrefix_some ha
  have hv : ((s.sentPrefix header lits).exact.get).script.vars = s.vars := by
    show (s.script.written header).script.vars = _
    rw [Script.written, ScriptPrefix.extend_script]; rfl
  have hd : ((s.sentPrefix header lits).exact.get).script.datatypes = s.datatypes := by
    show (s.script.written header).script.datatypes = _
    rw [Script.written, ScriptPrefix.extend_script]; rfl
  rw [hd, hv, hcache, hlits] at hp2
  refine ⟨{ s.absBase lits with asserts := (ps1 ++ ps2) ++ litOrder lits s.vars.length }, ?_, ?_⟩
  · unfold TreeScript.absWith TreeScript.absParts
    rw [show ({ s with asserts := s.asserts ++ goals } : TreeScript).hasStrings lits = s.hasStrings lits from rfl]
    simp only [guard, h1, h2, Bool.not_false, ite_true, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
    rw [Term.scodeAsserts_append, hp1, hp2]
    simp [TreeScript.absBase]
  · simp only [ScriptPrefix.keyed, hpre, horder]
    rw [ScriptPrefix.ask_text, List.append_assoc]

theorem whole_exact_text (e : TreeScript) (header lits : List String) :
    ((({ e with asserts := [] } : TreeScript).sentPrefix header lits).exactAsk e.asserts).text () = e.script.text header :=
  exact_text _ header lits e.asserts

theorem whole_abs_text {e : TreeScript} {header lits : List String} {a : AbstractPrefix} {k : Keyed}
    (h : (({ e with asserts := [] } : TreeScript).sentPrefix header lits).absAsk e.asserts = some (a, k)) :
    ∃ v, e.absWith lits = some v ∧ k.text () = v.script.text header := abs_text h

end Tazuna.Smt
